/-
  VerifiedRingbuf.OracleMain
  Persistent JSONL differential oracle executable (`lake exe spec-oracle`) driving
  the formally verified `VerifiedRingbuf.Spsc` and `VerifiedRingbuf.Gcra` functions.
  All `UInt64` fields are serialized as exact decimal strings to avoid JSON float loss.
-/
import Lean.Data.Json
import VerifiedRingbuf.Spsc
import VerifiedRingbuf.Gcra

open Lean
open VerifiedRingbuf.Spsc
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
  let mut ring : SpscRing kNat UInt64 :=
    { head := initIdx, tail := initIdx, slots := fun _ => none, popped := [] }
  let mut results : Array Json := #[]
  for opJ in opsArr do
    let opName ← (← opJ.getObjVal? "op").getStr?
    match opName with
    | "push" =>
      let v ← parseU64Str (← opJ.getObjVal? "v")
      let beforeLen := (ring.tail - ring.head).toNat
      let ring' := stepSpsc ring (.push v)
      let afterLen := (ring'.tail - ring'.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("ok", Json.bool (afterLen > beforeLen)), ("len", Json.num afterLen)])
    | "pop" =>
      let prevPoppedLen := ring.popped.length
      let ring' := stepSpsc ring .pop
      let poppedVal := ring'.popped[prevPoppedLen]?.join
      let afterLen := (ring'.tail - ring'.head).toNat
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
      let beforeLen := (ring.tail - ring.head).toNat
      let ring' := stepSpsc ring (.pushSlice vsAcc.reverse)
      let afterLen := (ring'.tail - ring'.head).toNat
      ring := ring'
      results := results.push (Json.mkObj [("n", Json.num (afterLen - beforeLen)), ("len", Json.num afterLen)])
    | "pop_slice" =>
      let count ← (← opJ.getObjVal? "n").getNat?
      if count > maxSliceItems then
        throw s!"pop_slice count exceeds limit {maxSliceItems}"
      let prevPoppedLen := ring.popped.length
      let ring' := stepSpsc ring (.popSlice count)
      let newlyPopped := ring'.popped.drop prevPoppedLen
      let afterLen := (ring'.tail - ring'.head).toNat
      ring := ring'
      let mut outArr : Array Json := #[]
      for optV in newlyPopped do
        match optV with
        | some v => outArr := outArr.push (u64Json v)
        | none => pure ()
      results := results.push (Json.mkObj [("vs", Json.arr outArr), ("len", Json.num afterLen)])
    | other => throw s!"unknown spsc op: {other}"
  return Json.mkObj [("ok", Json.bool true), ("results", Json.arr results)]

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
    let (allowed, nextTat) := gcraStep t tau tat now cost
    let retry := gcraRetryAfter t tau tat now cost
    tat := nextTat
    results := results.push (Json.mkObj [
      ("allowed", Json.bool allowed),
      ("tat", u64Json nextTat),
      ("retry", u64Json retry)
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
