/-
  VerifiedRingbuf.OracleMain
  Persistent JSONL differential oracle executable (`lake exe spec-oracle`) driving
  the formally verified `VerifiedRingbuf.Spsc` and `VerifiedRingbuf.Gcra` functions.
  All `UInt64` fields are serialized as exact decimal strings to avoid JSON float loss.
-/
import Lean.Data.Json
import VerifiedRingbuf.Spsc
import VerifiedRingbuf.IndexEpoch
import VerifiedRingbuf.Gcra

open Lean
open VerifiedRingbuf.Spsc
open VerifiedRingbuf.IndexEpoch
open VerifiedRingbuf.Gcra

private def maxLineBytes : Nat := 262144
private def maxJsonDepth : Nat := 64
private def maxOpsPerTrace : Nat := 256
private def maxSliceItems : Nat := 64

private def parseU64Str (j : Json) : Except String UInt64 := do
  let s ← j.getStr?
  let some n := s.toNat?
    | throw s!"invalid unsigned decimal string: {s}"
  if n >= UInt64.size then
    throw s!"u64 overflow in decimal string: {s}"
  return UInt64.ofNat n

private def parseU32Str (j : Json) : Except String UInt32 := do
  let s ← j.getStr?
  let some n := s.toNat?
    | throw s!"invalid unsigned decimal string: {s}"
  if n >= UInt32.size then
    throw s!"u32 overflow in decimal string: {s}"
  return UInt32.ofNat n

private def u64Json (v : UInt64) : Json :=
  Json.str (toString v.toNat)

/-- Tail-recursive single-pass JSON nesting-depth guard (`O(N)` time, `O(1)` stack). -/
private def checkJsonDepth (s : String) : Bool :=
  let rec go (pos : String.Pos) (depth : Nat) (inStr esc : Bool) : Bool :=
    if h : pos < s.endPos then
      let c := s.get pos
      let nextPos := s.next pos
      if inStr then
        if esc then go nextPos depth true false
        else if c == '\\' then go nextPos depth true true
        else if c == '"' then go nextPos depth false false
        else go nextPos depth true false
      else
        if c == '"' then go nextPos depth true false
        else if c == '[' || c == '{' then
          let d' := depth + 1
          if d' > maxJsonDepth then false else go nextPos d' false false
        else if c == ']' || c == '}' then
          go nextPos (depth - 1) false false
        else
          go nextPos depth false false
    else
      true
  termination_by s.endPos.byteIdx - pos.byteIdx
  decreasing_by
    all_goals
      have hlt : pos.byteIdx < (s.next pos).byteIdx := String.lt_next s pos
      have hend : pos.byteIdx < s.endPos.byteIdx := h
      omega
  go 0 0 false false

private def runSpscTrace (obj : Json) : Except String Json := do
  let kNat ← (← obj.getObjVal? "k").getNat?
  if kNat < 1 || kNat > 12 then
    throw s!"k out of oracle bounds [1, 12]: {kNat}"
  let initIdx ← parseU64Str (← obj.getObjVal? "init_idx")
  let opsArr ← (← obj.getObjVal? "ops").getArr?
  if opsArr.size > maxOpsPerTrace then
    throw s!"ops count exceeds limit {maxOpsPerTrace}"
  let cap := (cap64 kNat).toNat
  let mut ring : SpscExtRing kNat UInt64 := initSpscExtRing kNat initIdx
  let mut results : Array Json := #[]
  for opJ in opsArr do
    let opName ← (← opJ.getObjVal? "op").getStr?
    match opName with
    | "push" =>
      let v ← parseU64Str (← opJ.getObjVal? "v")
      let beforeLen := (ring.core.tail - ring.core.head).toNat
      let ring' := stepSpscExt ring (.base (.push v))
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("ok", Json.bool (afterLen > beforeLen)), ("len", Json.num afterLen)])
    | "pop" =>
      let prevPoppedLen := ring.core.popped.length
      let ring' := stepSpscExt ring (.base .pop)
      let poppedVal := ring'.core.popped[prevPoppedLen]?.join
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      let vJson := match poppedVal with | some v => u64Json v | none => Json.null
      results := results.push (Json.mkObj [("v", vJson), ("len", Json.num afterLen)])
    | "push_slice" =>
      let vsArr ← (← opJ.getObjVal? "vs").getArr?
      if vsArr.size > maxSliceItems then
        throw s!"push_slice length exceeds limit {maxSliceItems}"
      let mut vsAcc : List UInt64 := []
      for item in vsArr do
        vsAcc := (← parseU64Str item) :: vsAcc
      let beforeLen := (ring.core.tail - ring.core.head).toNat
      let ring' := stepSpscExt ring (.base (.pushSlice vsAcc.reverse))
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("n", Json.num (afterLen - beforeLen)), ("len", Json.num afterLen)])
    | "pop_slice" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"pop_slice count exceeds limit {maxSliceItems}"
      let prevPoppedLen := ring.core.popped.length
      let ring' := stepSpscExt ring (.base (.popSlice count))
      let newlyPopped := ring'.core.popped.drop prevPoppedLen
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      let mut outArr : Array Json := #[]
      for optV in newlyPopped do
        match optV with
        | some v => outArr := outArr.push (u64Json v)
        | none => pure ()
      results := results.push (Json.mkObj [("vs", Json.arr outArr), ("len", Json.num afterLen)])
    | "peek" =>
      let prevPeekedLen := ring.peeked.length
      let ring' := stepSpscExt ring .peek
      let peekedVal := ring'.peeked[prevPeekedLen]?.join
      ring := ring'
      let vJson := match peekedVal with | some v => u64Json v | none => Json.null
      results := results.push (Json.mkObj [("v", vJson)])
    | "peek_slice" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"peek_slice count exceeds limit {maxSliceItems}"
      let prevPeekedLen := ring.peeked.length
      let ring' := stepSpscExt ring (.peekSlice count)
      let newlyPeeked := ring'.peeked.drop prevPeekedLen
      ring := ring'
      let mut outArr : Array Json := #[]
      for optV in newlyPeeked do
        match optV with
        | some v => outArr := outArr.push (u64Json v)
        | none => pure ()
      results := results.push (Json.mkObj [("vs", Json.arr outArr)])
    | "discard" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"discard count exceeds limit {maxSliceItems}"
      let prevDisc := ring.discardedTotal
      let ring' := stepSpscExt ring (.discard count)
      ring := ring'
      results := results.push (Json.mkObj [("n", Json.num (ring'.discardedTotal - prevDisc))])
    | "available_slots" =>
      let ring' := stepSpscExt ring .availableSlots
      let free := cap - (ring'.core.tail - ring'.prodCachedHead).toNat
      ring := ring'
      results := results.push (Json.mkObj [("free", Json.num free)])
    | "readable_len" =>
      let ring' := stepSpscExt ring .readableLen
      let avail := (ring'.consCachedTail - ring'.core.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("len", Json.num avail)])
    | "reset_prod_watermark" =>
      ring := stepSpscExt ring .resetProdWatermark
      results := results.push (Json.mkObj [])
    | "reset_cons_watermark" =>
      ring := stepSpscExt ring .resetConsWatermark
      results := results.push (Json.mkObj [])
    | other => throw s!"unknown spsc op: {other}"
  let finalLen := (ring.core.tail - ring.core.head).toNat
  return Json.mkObj [
    ("ok", Json.bool true),
    ("results", Json.arr results),
    ("prod_hwm", Json.num ring.prodHwm),
    ("cons_hwm", Json.num ring.consHwm),
    ("true_hwm", Json.num ring.trueHwm),
    ("pushed", Json.num ring.pushedTotal),
    ("popped", Json.num ring.poppedTotal),
    ("discarded", Json.num ring.discardedTotal),
    ("full_rejections", Json.num ring.fullRejections),
    ("empty_polls", Json.num ring.emptyPolls),
    ("len", Json.num finalLen)
  ]

private def runSpsc32Trace (obj : Json) : Except String Json := do
  let kNat ← (← obj.getObjVal? "k").getNat?
  if kNat < 1 || kNat > 12 then
    throw s!"k out of oracle bounds [1, 12]: {kNat}"
  let initIdx ← parseU32Str (← obj.getObjVal? "init_idx")
  let opsArr ← (← obj.getObjVal? "ops").getArr?
  if opsArr.size > maxOpsPerTrace then
    throw s!"ops count exceeds limit {maxOpsPerTrace}"
  let cap := (cap32 kNat).toNat
  let mut ring : SpscExtRing32 kNat UInt64 := initSpscExtRing32 kNat initIdx
  let mut results : Array Json := #[]
  for opJ in opsArr do
    let opName ← (← opJ.getObjVal? "op").getStr?
    match opName with
    | "push" =>
      let v ← parseU64Str (← opJ.getObjVal? "v")
      let beforeLen := (ring.core.tail - ring.core.head).toNat
      let ring' := stepSpscExt32 ring (.base (.push v))
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("ok", Json.bool (afterLen > beforeLen)), ("len", Json.num afterLen)])
    | "pop" =>
      let prevPoppedLen := ring.core.popped.length
      let ring' := stepSpscExt32 ring (.base .pop)
      let poppedVal := ring'.core.popped[prevPoppedLen]?.join
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      let vJson := match poppedVal with | some v => u64Json v | none => Json.null
      results := results.push (Json.mkObj [("v", vJson), ("len", Json.num afterLen)])
    | "push_slice" =>
      let vsArr ← (← opJ.getObjVal? "vs").getArr?
      if vsArr.size > maxSliceItems then
        throw s!"push_slice length exceeds limit {maxSliceItems}"
      let mut vsAcc : List UInt64 := []
      for item in vsArr do
        vsAcc := (← parseU64Str item) :: vsAcc
      let beforeLen := (ring.core.tail - ring.core.head).toNat
      let ring' := stepSpscExt32 ring (.base (.pushSlice vsAcc.reverse))
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("n", Json.num (afterLen - beforeLen)), ("len", Json.num afterLen)])
    | "pop_slice" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"pop_slice count exceeds limit {maxSliceItems}"
      let prevPoppedLen := ring.core.popped.length
      let ring' := stepSpscExt32 ring (.base (.popSlice count))
      let newlyPopped := ring'.core.popped.drop prevPoppedLen
      let afterLen := (ring'.core.tail - ring'.core.head).toNat
      ring := ring'
      let mut outArr : Array Json := #[]
      for optV in newlyPopped do
        match optV with
        | some v => outArr := outArr.push (u64Json v)
        | none => pure ()
      results := results.push (Json.mkObj [("vs", Json.arr outArr), ("len", Json.num afterLen)])
    | "peek" =>
      let prevPeekedLen := ring.peeked.length
      let ring' := stepSpscExt32 ring .peek
      let peekedVal := ring'.peeked[prevPeekedLen]?.join
      ring := ring'
      let vJson := match peekedVal with | some v => u64Json v | none => Json.null
      results := results.push (Json.mkObj [("v", vJson)])
    | "peek_slice" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"peek_slice count exceeds limit {maxSliceItems}"
      let prevPeekedLen := ring.peeked.length
      let ring' := stepSpscExt32 ring (.peekSlice count)
      let newlyPeeked := ring'.peeked.drop prevPeekedLen
      ring := ring'
      let mut outArr : Array Json := #[]
      for optV in newlyPeeked do
        match optV with
        | some v => outArr := outArr.push (u64Json v)
        | none => pure ()
      results := results.push (Json.mkObj [("vs", Json.arr outArr)])
    | "discard" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"discard count exceeds limit {maxSliceItems}"
      let prevDisc := ring.discardedTotal
      let ring' := stepSpscExt32 ring (.discard count)
      ring := ring'
      results := results.push (Json.mkObj [("n", Json.num (ring'.discardedTotal - prevDisc))])
    | "available_slots" =>
      let ring' := stepSpscExt32 ring .availableSlots
      let free := cap - (ring'.core.tail - ring'.prodCachedHead).toNat
      ring := ring'
      results := results.push (Json.mkObj [("free", Json.num free)])
    | "readable_len" =>
      let ring' := stepSpscExt32 ring .readableLen
      let avail := (ring'.consCachedTail - ring'.core.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("len", Json.num avail)])
    | "reset_prod_watermark" =>
      ring := stepSpscExt32 ring .resetProdWatermark
      results := results.push (Json.mkObj [])
    | "reset_cons_watermark" =>
      ring := stepSpscExt32 ring .resetConsWatermark
      results := results.push (Json.mkObj [])
    | other => throw s!"unknown spsc32 op: {other}"
  let finalLen := (ring.core.tail - ring.core.head).toNat
  return Json.mkObj [
    ("ok", Json.bool true),
    ("results", Json.arr results),
    ("prod_hwm", Json.num ring.prodHwm),
    ("cons_hwm", Json.num ring.consHwm),
    ("true_hwm", Json.num ring.trueHwm),
    ("pushed", Json.num ring.pushedTotal),
    ("popped", Json.num ring.poppedTotal),
    ("discarded", Json.num ring.discardedTotal),
    ("full_rejections", Json.num ring.fullRejections),
    ("empty_polls", Json.num ring.emptyPolls),
    ("len", Json.num finalLen)
  ]

private def runGcraTrace (obj : Json) : Except String Json := do
  let t ← parseU64Str (← obj.getObjVal? "t")
  let tau ← parseU64Str (← obj.getObjVal? "tau")
  let mut tat ← parseU64Str (← obj.getObjVal? "init_tat")
  let stepsArr ← (← obj.getObjVal? "steps").getArr?
  if stepsArr.size > maxOpsPerTrace then
    throw s!"steps count exceeds limit {maxOpsPerTrace}"
  let mut results : Array Json := #[]
  for stJ in stepsArr do
    let now ← parseU64Str (← stJ.getObjVal? "now")
    let cost ← parseU64Str (← stJ.getObjVal? "cost")
    let prevTat := tat
    let remaining := gcraRemainingCells t tau prevTat now
    let (allowed, nextTat) := gcraStep t tau prevTat now cost
    let retry := gcraRetryAfter t tau prevTat now cost
    tat := nextTat
    results := results.push (Json.mkObj [
      ("allowed", Json.bool allowed),
      ("tat", u64Json nextTat),
      ("retry", u64Json retry),
      ("remaining", u64Json remaining)
    ])
  return Json.mkObj [("ok", Json.bool true), ("results", Json.arr results)]

private def errJson (msg : String) : Json :=
  Json.mkObj [("ok", Json.bool false), ("error", Json.str msg)]

private def handleLine (line : String) : Json :=
  if line.utf8ByteSize > maxLineBytes then
    errJson "input line exceeds size limit"
  else if !checkJsonDepth line then
    errJson s!"json nesting depth exceeds limit {maxJsonDepth}"
  else
    match Json.parse line with
    | .error err => errJson err
    | .ok j =>
      let res : Except String Json := do
        let kind ← (← j.getObjVal? "kind").getStr?
        match kind with
        | "spsc" => runSpscTrace j
        | "spsc32" => runSpsc32Trace j
        | "gcra" => runGcraTrace j
        | other => throw s!"unknown trace kind: {other}"
      match res with
      | .ok out => out
      | .error err => errJson err

/-- Reads one `\n`-terminated line byte-by-byte through libc-buffered `stdin` so interactive
    pipes never block waiting for a full chunk, while discarding bytes past `maxLineBytes`
    without buffering unbounded memory. -/
private partial def readBoundedLine (stdin : IO.FS.Stream) : IO (Option (Except String String)) := do
  let rec go (acc : ByteArray) (overflowed : Bool) : IO (Option (Except String String)) := do
    let b ← stdin.read 1
    if h : 0 < b.size then
      let byte := b[0]'h
      if byte == 10 then
        if overflowed then
          return some (.error "input line exceeds size limit")
        else
          match String.fromUTF8? acc with
          | some s => return some (.ok s)
          | none => return some (.error "invalid utf-8")
      else if overflowed then
        go acc true
      else if acc.size >= maxLineBytes then
        go ByteArray.empty true
      else
        go (acc.push byte) false
    else
      if overflowed then return some (.error "input line exceeds size limit")
      else if acc.isEmpty then return none
      else
        match String.fromUTF8? acc with
        | some s => return some (.ok s)
        | none => return some (.error "invalid utf-8")
  go (ByteArray.mkEmpty 256) false

partial def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO UInt32 := do
    match ← readBoundedLine stdin with
    | none => return 0
    | some (.error err) =>
      stdout.putStrLn (errJson err).compress
      stdout.flush
      loop
    | some (.ok line) =>
      let trimmed := line.trim
      if !trimmed.isEmpty then
        stdout.putStrLn (handleLine trimmed).compress
        stdout.flush
      loop
  loop
