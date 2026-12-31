/-
  VerifiedRingbuf.VerifyAxioms
  Kernel environment inspector enforcing:
  1. Every required proof target AND its frozen statement pin in `SpecPin` exists as `thmInfo`.
  2. Transitive axiom closure (`Lean.CollectAxioms`) contains ONLY `{propext, Quot.sound, Classical.choice}`
     — zero `sorryAx`, zero `Lean.trustCompiler` / `Lean.ofReduceBool`, zero custom axioms.
  3. Transitive kernel constant closure of each theorem's type & proof has zero `unsafe` constants.
  4. Verified proof modules contain zero `unsafe`, `axiom`, or `opaque` declarations (including
     `private` user declarations; only compiler-generated LCNF IR suffixes are excluded).
  5. Source guard rejects `debug.skipKernelTC`, `implemented_by`, and `@[extern` in verified `.lean` files.
  6. Enforces exact expected target count (`defaultTargets.length == 64` across 5 verified modules).
-/
import Lean
import VerifiedRingbuf.BitVecLemmas
import VerifiedRingbuf.Spsc
import VerifiedRingbuf.IndexEpoch
import VerifiedRingbuf.Gcra
import VerifiedRingbuf.SpecPin

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Quot.sound, ``Classical.choice]

private def defaultTargets : List Name :=
  [ ``VerifiedRingbuf.Spsc.spsc_producer_slot_disjoint
  , ``VerifiedRingbuf.Spsc.spsc_producer_batch_disjoint
  , ``VerifiedRingbuf.Spsc.spsc_producer_slot_disjoint_u32
  , ``VerifiedRingbuf.Spsc.spsc_fifo_refinement_from
  , ``VerifiedRingbuf.Spsc.spsc_fifo_refinement
  , ``VerifiedRingbuf.Spsc.spsc_two_segment_bounds
  , ``VerifiedRingbuf.Spsc.spsc_two_segment_index_bijection
  , ``VerifiedRingbuf.Spsc.spsc_two_segment_disjoint_from_live
  , ``VerifiedRingbuf.Spsc.spsc_two_segment_push_pop_equiv
  , ``VerifiedRingbuf.Spsc.spsc_ext_conservative_projection
  , ``VerifiedRingbuf.Spsc.spsc_peek_preserves_ring_and_matches_prefix
  , ``VerifiedRingbuf.Spsc.spsc_discard_refines_drop
  , ``VerifiedRingbuf.Spsc.spsc_consumer_watermark_lower_bound
  , ``VerifiedRingbuf.Spsc.spsc_producer_refreshed_watermark_sound
  , ``VerifiedRingbuf.Spsc.spsc_watermark_epoch_monotone
  , ``VerifiedRingbuf.Spsc.spsc_telemetry_conservation
  , ``VerifiedRingbuf.Spsc.spsc_ext_observation_refinement_from
  , ``VerifiedRingbuf.IndexEpoch.bitvec_epoch_sub_exact
  , ``VerifiedRingbuf.IndexEpoch.bitvec_epoch_mask_invariant
  , ``VerifiedRingbuf.IndexEpoch.bitvec_epoch_capacity_tightness
  , ``VerifiedRingbuf.IndexEpoch.spsc_u32_batch_and_two_segment_disjoint
  , ``VerifiedRingbuf.IndexEpoch.spsc_u32_fifo_refinement_from
  , ``VerifiedRingbuf.IndexEpoch.spsc_u64_to_u32_projection_equiv
  , ``VerifiedRingbuf.Gcra.gcra_tat_monotone
  , ``VerifiedRingbuf.Gcra.gcra_overflow_safe
  , ``VerifiedRingbuf.Gcra.gcra_retry_after_zero_iff_allowed
  , ``VerifiedRingbuf.Gcra.gcra_retry_after_admits
  , ``VerifiedRingbuf.Gcra.gcra_window_rate_bound_unordered
  , ``VerifiedRingbuf.Gcra.gcra_window_rate_bound_tight
  , ``VerifiedRingbuf.Gcra.gcra_window_rate_bound
  , ``VerifiedRingbuf.Gcra.gcra_weighted_window_rate_bound_unordered
  , ``VerifiedRingbuf.Gcra.gcra_remaining_cells_exact
  , ``VerifiedRingbuf.SpecPin.pin_spsc_producer_slot_disjoint
  , ``VerifiedRingbuf.SpecPin.pin_spsc_producer_batch_disjoint
  , ``VerifiedRingbuf.SpecPin.pin_spsc_producer_slot_disjoint_u32
  , ``VerifiedRingbuf.SpecPin.pin_spsc_fifo_refinement_from
  , ``VerifiedRingbuf.SpecPin.pin_spsc_fifo_refinement
  , ``VerifiedRingbuf.SpecPin.pin_spsc_two_segment_bounds
  , ``VerifiedRingbuf.SpecPin.pin_spsc_two_segment_index_bijection
  , ``VerifiedRingbuf.SpecPin.pin_spsc_two_segment_disjoint_from_live
  , ``VerifiedRingbuf.SpecPin.pin_spsc_two_segment_push_pop_equiv
  , ``VerifiedRingbuf.SpecPin.pin_spsc_ext_conservative_projection
  , ``VerifiedRingbuf.SpecPin.pin_spsc_peek_preserves_ring_and_matches_prefix
  , ``VerifiedRingbuf.SpecPin.pin_spsc_discard_refines_drop
  , ``VerifiedRingbuf.SpecPin.pin_spsc_consumer_watermark_lower_bound
  , ``VerifiedRingbuf.SpecPin.pin_spsc_producer_refreshed_watermark_sound
  , ``VerifiedRingbuf.SpecPin.pin_spsc_watermark_epoch_monotone
  , ``VerifiedRingbuf.SpecPin.pin_spsc_telemetry_conservation
  , ``VerifiedRingbuf.SpecPin.pin_spsc_ext_observation_refinement_from
  , ``VerifiedRingbuf.SpecPin.pin_bitvec_epoch_sub_exact
  , ``VerifiedRingbuf.SpecPin.pin_bitvec_epoch_mask_invariant
  , ``VerifiedRingbuf.SpecPin.pin_bitvec_epoch_capacity_tightness
  , ``VerifiedRingbuf.SpecPin.pin_spsc_u32_batch_and_two_segment_disjoint
  , ``VerifiedRingbuf.SpecPin.pin_spsc_u32_fifo_refinement_from
  , ``VerifiedRingbuf.SpecPin.pin_spsc_u64_to_u32_projection_equiv
  , ``VerifiedRingbuf.SpecPin.pin_gcra_tat_monotone
  , ``VerifiedRingbuf.SpecPin.pin_gcra_overflow_safe
  , ``VerifiedRingbuf.SpecPin.pin_gcra_retry_after_zero_iff_allowed
  , ``VerifiedRingbuf.SpecPin.pin_gcra_retry_after_admits
  , ``VerifiedRingbuf.SpecPin.pin_gcra_window_rate_bound_unordered
  , ``VerifiedRingbuf.SpecPin.pin_gcra_window_rate_bound_tight
  , ``VerifiedRingbuf.SpecPin.pin_gcra_window_rate_bound
  , ``VerifiedRingbuf.SpecPin.pin_gcra_weighted_window_rate_bound_unordered
  , ``VerifiedRingbuf.SpecPin.pin_gcra_remaining_cells_exact
  ]

private def verifiedModules : List Name :=
  [ `VerifiedRingbuf.BitVecLemmas
  , `VerifiedRingbuf.Spsc
  , `VerifiedRingbuf.IndexEpoch
  , `VerifiedRingbuf.Gcra
  , `VerifiedRingbuf.SpecPin
  ]

private def verifiedSourceFiles : List String :=
  [ "VerifiedRingbuf/BitVecLemmas.lean"
  , "VerifiedRingbuf/Spsc.lean"
  , "VerifiedRingbuf/IndexEpoch.lean"
  , "VerifiedRingbuf/Gcra.lean"
  , "VerifiedRingbuf/SpecPin.lean"
  ]

private def isMatchAux (s : String) : Bool :=
  s.startsWith "match_" && (s.drop 6).length > 0 && (s.drop 6).all Char.isDigit

/-- Distinguish LCNF/codegen auxiliary IR symbols from user declarations (preserving `_private.*`). -/
private def isCompilerAux (n : Name) : Bool :=
  match n with
  | .str p s =>
    s.startsWith "_cstage" || s.startsWith "_elambda_" || s.startsWith "_closed_" ||
    s.startsWith "_boxed" || s.startsWith "_rarg" || s.startsWith "_spec_" ||
    s.startsWith "_lambda_" || s == "splitter" || isMatchAux s ||
    isCompilerAux p
  | .num p _ => isCompilerAux p
  | .anonymous => false

private def parseRequireArgs (args : List String) : Except String (List Name) :=
  let rec go (rest : List String) (acc : List Name) : Except String (List Name) :=
    match rest with
    | [] => .ok acc.reverse
    | "--require" :: nameStr :: tail => go tail (nameStr.toName :: acc)
    | "--require" :: [] => .error "missing theorem name after --require"
    | flag :: _ => .error s!"unknown argument: {flag}"
  go args []

private partial def findUnsafeDeps (env : Environment) (root : Name) : List Name :=
  let rec dfs (worklist : List Name) (visited : NameSet) (bad : List Name) : List Name :=
    match worklist with
    | [] => bad.reverse
    | n :: rest =>
      if visited.contains n then dfs rest visited bad
      else
        let visited' := visited.insert n
        match env.find? n with
        | none => dfs rest visited' bad
        | some ci =>
          let bad' := if ci.isUnsafe then n :: bad else bad
          let typeDeps := ci.type.getUsedConstants.toList
          let valDeps := match ci.value? with | some v => v.getUsedConstants.toList | none => []
          dfs (typeDeps ++ valDeps ++ rest) visited' bad'
  dfs [root] {} []

private def checkTheorem (env : Environment) (target : Name) : IO Bool := do
  let some ci := env.find? target
    | do IO.eprintln s!"FAIL: required theorem not found: {target}"; return false
  match ci with
  | .thmInfo _ => pure ()
  | _ => IO.eprintln s!"FAIL: declaration is not a theorem (`thmInfo`): {target}"; return false
  let unsafeDeps := findUnsafeDeps env target
  if !unsafeDeps.isEmpty then
    IO.eprintln s!"FAIL: theorem {target} transitively references unsafe constants: {unsafeDeps}"
    return false
  let (_, st) := (CollectAxioms.collect target).run env |>.run {}
  let axioms := st.axioms.toList
  let disallowed := axioms.filter (fun ax => !allowedAxioms.contains ax)
  if !disallowed.isEmpty then
    IO.eprintln s!"FAIL: theorem {target} depends on disallowed axioms: {disallowed}"
    return false
  IO.println s!"OK   {target} axioms={axioms} unsafe_deps=0"
  return true

private def checkModuleClean (env : Environment) (modName : Name) : IO Bool := do
  let some modIdx := env.getModuleIdx? modName
    | do IO.eprintln s!"FAIL: verified module not loaded: {modName}"; return false
  let some modData := env.header.moduleData[modIdx.toNat]?
    | do IO.eprintln s!"FAIL: module data missing for: {modName}"; return false
  let mut ok := true
  let mut declCount : Nat := 0
  let mut thmCount : Nat := 0
  for ci in modData.constants do
    let name := ci.name
    match ci with
    | .thmInfo _ =>
      thmCount := thmCount + 1
      let (_, st) := (CollectAxioms.collect name).run env |>.run {}
      let disallowed := st.axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
      if !disallowed.isEmpty then
        IO.eprintln s!"FAIL: theorem {name} in {modName} uses disallowed axioms: {disallowed}"
        ok := false
    | _ => pure ()
    if !isCompilerAux name then
      declCount := declCount + 1
      if ci.isUnsafe then
        IO.eprintln s!"FAIL: unsafe declaration in {modName}: {name}"
        ok := false
      match ci with
      | .axiomInfo _ =>
        IO.eprintln s!"FAIL: custom axiom declaration in {modName}: {name}"
        ok := false
      | .opaqueInfo _ =>
        IO.eprintln s!"FAIL: opaque declaration in {modName}: {name}"
        ok := false
      | _ => pure ()
  if ok then
    IO.println s!"OK   module {modName} clean ({declCount} decls incl. private, {thmCount} theorems, 0 unsafe, 0 axioms, 0 sorryAx)"
  return ok

private def checkSourceGuard : IO Bool := do
  let forbiddenTokens : List String := ["debug.skipKernelTC", "implemented_by", "@[extern"]
  let mut ok := true
  for path in verifiedSourceFiles do
    let fp : System.FilePath := path
    if !(← fp.pathExists) then
      IO.eprintln s!"FAIL: verified source file missing: {path}"
      ok := false
    else
      let contents ← IO.FS.readFile fp
      for tok in forbiddenTokens do
        if (contents.splitOn tok).length > 1 then
          IO.eprintln s!"FAIL: forbidden token `{tok}` in {path}"
          ok := false
  if ok then
    IO.println s!"OK   source guard passed ({verifiedSourceFiles.length} files, 0 debug.skipKernelTC, 0 implemented_by, 0 @[extern)"
  return ok

def main (args : List String) : IO UInt32 := do
  let extraTargets ← match parseRequireArgs args with
    | .ok ts => pure ts
    | .error err => IO.eprintln s!"ERROR: {err}"; return 2
  initSearchPath (← findSysroot)
  let imports := verifiedModules.toArray.map fun m => ({ module := m } : Import)
  let env ← importModules imports {}
  let targets := defaultTargets ++ extraTargets
  let mut allOk ← checkSourceGuard
  if defaultTargets.length != 64 then
    IO.eprintln s!"FAIL: expected 64 default theorem/pin targets, got {defaultTargets.length}"
    allOk := false
  for m in verifiedModules do
    if !(← checkModuleClean env m) then allOk := false
  for t in targets do
    if !(← checkTheorem env t) then allOk := false
  if allOk then
    IO.println s!"PASS verified {targets.length} theorem/pin targets across {verifiedModules.length} module(s); 0 sorryAx, 0 unsafe, 0 trustCompiler"
    return 0
  else
    IO.eprintln "FAIL axiom verification gate failed"
    return 1
