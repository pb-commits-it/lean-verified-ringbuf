/-
  VerifiedRingbuf.Gcra
  Machine-checked Lean 4 specification and proofs for a Generic Cell Rate Algorithm
  (GCRA) nanosecond rate limiter over fixed-width `UInt64` timestamps.
-/

namespace VerifiedRingbuf.Gcra

private def u64MaxNat : Nat := UInt64.size - 1

/-- Saturating `UInt64` addition. -/
def satAdd64 (a b : UInt64) : UInt64 :=
  if a.toNat + b.toNat ≥ UInt64.size then UInt64.ofNat u64MaxNat else a + b

/-- Saturating `UInt64` subtraction. -/
def satSub64 (a b : UInt64) : UInt64 :=
  if a < b then 0 else a - b

/-- Saturating `UInt64` multiplication. -/
def satMul64 (a b : UInt64) : UInt64 :=
  if a.toNat * b.toNat ≥ UInt64.size then UInt64.ofNat u64MaxNat else a * b

/-- Checked `UInt64` addition returning `none` on overflow. -/
def checkedAdd64 (a b : UInt64) : Option UInt64 :=
  if a.toNat + b.toNat < UInt64.size then some (a + b) else none

/-- Checked `UInt64` multiplication returning `none` on overflow. -/
def checkedMul64 (a b : UInt64) : Option UInt64 :=
  if a.toNat * b.toNat < UInt64.size then some (a * b) else none

/-- Fail-closed GCRA Theoretical Arrival Time (TAT) step over `UInt64` nanoseconds.
    Rejects any request whose new TAT would overflow `UInt64` (preserving the exact
    window rate bound up to `u64::MAX`), and otherwise admits iff `tat' - tau_ns ≤ now_ns`. -/
def gcraStep (t_ns tau_ns tat_ns now_ns cost : UInt64) : Bool × UInt64 :=
  let base := max tat_ns now_ns
  match checkedMul64 t_ns cost with
  | none => (false, tat_ns)
  | some inc =>
    match checkedAdd64 base inc with
    | none => (false, tat_ns)
    | some tat' =>
      if satSub64 tat' tau_ns ≤ now_ns then (true, tat') else (false, tat_ns)

/-- Exact retry delay in nanoseconds (`0` iff allowed; `u64::MAX` iff the request can never
    be admitted under this config/state without overflow, including `t * cost > tau`). -/
def gcraRetryAfter (t_ns tau_ns tat_ns now_ns cost : UInt64) : UInt64 :=
  let base := max tat_ns now_ns
  match checkedMul64 t_ns cost with
  | none => UInt64.ofNat u64MaxNat
  | some inc =>
    match checkedAdd64 base inc with
    | none => UInt64.ofNat u64MaxNat
    | some tat' =>
      let allowAt := satSub64 tat' tau_ns
      if allowAt ≤ now_ns then 0
      else if tau_ns < inc then UInt64.ofNat u64MaxNat
      else allowAt - now_ns

private theorem satSub64_toNat (a b : UInt64) : (satSub64 a b).toNat = a.toNat - b.toNat := by
  unfold satSub64
  by_cases h : a < b
  · simp only [h, ↓reduceIte]
    have hlt : a.toNat < b.toNat := h
    have : a.toNat - b.toNat = 0 := by omega
    rw [this]; rfl
  · simp only [h, ↓reduceIte]
    have hle : b ≤ a := by
      change b.toNat ≤ a.toNat
      have : ¬ (a.toNat < b.toNat) := h
      omega
    exact UInt64.toNat_sub_of_le a b hle

private theorem max_u64_toNat (a b : UInt64) : (max a b).toNat = max a.toNat b.toNat := by
  change (if a ≤ b then b else a).toNat = if a.toNat ≤ b.toNat then b.toNat else a.toNat
  by_cases h : a ≤ b
  · have h' : a.toNat ≤ b.toNat := h
    simp [h, h']
  · have h' : ¬ (a.toNat ≤ b.toNat) := h
    simp [h, h']

private theorem checkedMul64_some {a b r : UInt64} (h : checkedMul64 a b = some r) :
    r.toNat = a.toNat * b.toNat ∧ a.toNat * b.toNat < UInt64.size := by
  unfold checkedMul64 at h
  by_cases hlt : a.toNat * b.toNat < UInt64.size
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨?_, hlt⟩
    rw [UInt64.toNat_mul]
    exact Nat.mod_eq_of_lt hlt
  · simp only [hlt, ↓reduceIte] at h
    cases h

private theorem checkedAdd64_some {a b r : UInt64} (h : checkedAdd64 a b = some r) :
    r.toNat = a.toNat + b.toNat ∧ a.toNat + b.toNat < UInt64.size := by
  unfold checkedAdd64 at h
  by_cases hlt : a.toNat + b.toNat < UInt64.size
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨?_, hlt⟩
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt hlt
  · simp only [hlt, ↓reduceIte] at h
    cases h

/-- Accepted steps compute exact overflow-free arithmetic and respect the burst window. -/
theorem gcra_overflow_safe (t tau tat now cost : UInt64) :
    (gcraStep t tau tat now cost).1 = true →
      max tat.toNat now.toNat + t.toNat * cost.toNat = (gcraStep t tau tat now cost).2.toNat ∧
      (gcraStep t tau tat now cost).2.toNat ≤ now.toNat + tau.toNat := by
  intro hall
  unfold gcraStep at hall ⊢
  cases hmul : checkedMul64 t cost with
  | none => simp [hmul] at hall
  | some inc =>
    cases hadd : checkedAdd64 (max tat now) inc with
    | none => simp [hmul, hadd] at hall
    | some tat' =>
      simp only [hmul, hadd] at hall ⊢
      by_cases hcond : satSub64 tat' tau ≤ now
      · simp only [hcond, ↓reduceIte]
        have hm := (checkedMul64_some hmul).1
        have ha := (checkedAdd64_some hadd).1
        have hsub : (satSub64 tat' tau).toNat ≤ now.toNat := hcond
        rw [satSub64_toNat] at hsub
        rw [max_u64_toNat] at ha
        omega
      · simp [hcond] at hall

/-- TAT never decreases across any accepted or rejected GCRA step. -/
theorem gcra_tat_monotone (t tau tat now cost : UInt64) :
    tat ≤ (gcraStep t tau tat now cost).2 := by
  change tat.toNat ≤ (gcraStep t tau tat now cost).2.toNat
  unfold gcraStep
  cases hmul : checkedMul64 t cost with
  | none => simp [hmul]
  | some inc =>
    cases hadd : checkedAdd64 (max tat now) inc with
    | none => simp [hmul, hadd]
    | some tat' =>
      simp only [hmul, hadd]
      by_cases hcond : satSub64 tat' tau ≤ now
      · simp only [hcond, ↓reduceIte]
        have ha := (checkedAdd64_some hadd).1
        rw [max_u64_toNat] at ha
        omega
      · simp only [hcond, ↓reduceIte]
        exact Nat.le_refl _

/-- Retry delay is zero if and only if the request was accepted. -/
theorem gcra_retry_after_zero_iff_allowed (t tau tat now cost : UInt64) :
    (gcraStep t tau tat now cost).1 = true ↔ gcraRetryAfter t tau tat now cost = 0 := by
  have hmax_ne : UInt64.ofNat u64MaxNat ≠ 0 := by decide
  unfold gcraStep gcraRetryAfter
  cases hmul : checkedMul64 t cost with
  | none => simp [hmul, hmax_ne]
  | some inc =>
    cases hadd : checkedAdd64 (max tat now) inc with
    | none => simp [hmul, hadd, hmax_ne]
    | some tat' =>
      simp only [hmul, hadd]
      by_cases hcond : satSub64 tat' tau ≤ now
      · simp [hcond]
      · simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff]
        by_cases hburst : tau < inc
        · simp [hburst, hmax_ne]
        · simp only [hburst, ↓reduceIte]
          intro hz
          have hgt : now.toNat < (satSub64 tat' tau).toNat := by
            have : ¬ ((satSub64 tat' tau).toNat ≤ now.toNat) := hcond
            omega
          have hle : now ≤ satSub64 tat' tau := by
            change now.toNat ≤ (satSub64 tat' tau).toNat; omega
          have hsub : (satSub64 tat' tau - now).toNat = (satSub64 tat' tau).toNat - now.toNat :=
            UInt64.toNat_sub_of_le _ _ hle
          have htoNat := congrArg UInt64.toNat hz
          rw [hsub] at htoNat
          have h0 : (0 : UInt64).toNat = 0 := rfl
          rw [h0] at htoNat
          omega

/-- Whenever a rejected request returns a finite retry delay (`retry ≠ u64::MAX`),
    `now + retry` does not overflow `UInt64` and retrying at `now + retry` with the
    same `tat` is guaranteed to be admitted (proving zero retry livelock). -/
theorem gcra_retry_after_admits (t tau tat now cost : UInt64)
    (hrej : (gcraStep t tau tat now cost).1 = false)
    (hfinite : gcraRetryAfter t tau tat now cost ≠ UInt64.ofNat u64MaxNat) :
    now.toNat + (gcraRetryAfter t tau tat now cost).toNat < UInt64.size ∧
    (gcraStep t tau tat (now + gcraRetryAfter t tau tat now cost) cost).1 = true := by
  unfold gcraStep at hrej
  unfold gcraRetryAfter at hfinite ⊢
  cases hmul : checkedMul64 t cost with
  | none => simp [hmul] at hfinite
  | some inc =>
    cases hadd : checkedAdd64 (max tat now) inc with
    | none => simp [hmul, hadd] at hfinite
    | some tat' =>
      simp only [hmul, hadd] at hrej hfinite ⊢
      by_cases hcond : satSub64 tat' tau ≤ now
      · simp [hcond] at hrej
      · simp only [hcond, ↓reduceIte] at hfinite ⊢
        by_cases hburst : tau < inc
        · simp [hburst] at hfinite
        · simp only [hburst, ↓reduceIte]
          have hm := checkedMul64_some hmul
          have ha := checkedAdd64_some hadd
          have hinc_le_tau : inc.toNat ≤ tau.toNat := by
            have : ¬ (tau.toNat < inc.toNat) := hburst
            omega
          have hnow_lt_allow : now.toNat < (satSub64 tat' tau).toNat := by
            have : ¬ ((satSub64 tat' tau).toNat ≤ now.toNat) := hcond
            omega
          have hallow_nat : (satSub64 tat' tau).toNat = tat'.toNat - tau.toNat := satSub64_toNat tat' tau
          have hbase_nat : (max tat now).toNat = max tat.toNat now.toNat := max_u64_toNat tat now
          have hnow_lt_tat : now.toNat < tat.toNat := by omega
          have hallow_le_tat : (satSub64 tat' tau).toNat ≤ tat.toNat := by omega
          have htat_lt_size : tat.toNat < UInt64.size := tat.toBitVec.isLt
          have hle_na : now ≤ satSub64 tat' tau := by
            change now.toNat ≤ (satSub64 tat' tau).toNat; omega
          have hretry_nat : (satSub64 tat' tau - now).toNat = (satSub64 tat' tau).toNat - now.toNat :=
            UInt64.toNat_sub_of_le _ _ hle_na
          have hsum_lt : now.toNat + (satSub64 tat' tau - now).toNat < UInt64.size := by omega
          refine ⟨hsum_lt, ?_⟩
          have hnow'_eq : now + (satSub64 tat' tau - now) = satSub64 tat' tau := by
            apply UInt64.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            change (now + (satSub64 tat' tau - now)).toNat = (satSub64 tat' tau).toNat
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt hsum_lt, hretry_nat]
            omega
          rw [hnow'_eq]
          have hmax_eq : max tat (satSub64 tat' tau) = max tat now := by
            apply UInt64.eq_of_toBitVec_eq
            apply BitVec.eq_of_toNat_eq
            change (max tat (satSub64 tat' tau)).toNat = (max tat now).toNat
            rw [max_u64_toNat, max_u64_toNat]
            omega
          unfold gcraStep
          simp only [hmul, hmax_eq, hadd]
          have hrefl : satSub64 tat' tau ≤ satSub64 tat' tau := Nat.le_refl _
          simp [hrefl]

/-- Fold unit-cost (`cost = 1`) GCRA steps over a list of arrival timestamps, returning
    `(accepted_count, final_tat)`. -/
def runGcraEvents (t tau : UInt64) : UInt64 → List UInt64 → Nat × UInt64
  | tat, [] => (0, tat)
  | tat, e :: es =>
    let (ok, tat') := gcraStep t tau tat e 1
    let (rest, tatFinal) := runGcraEvents t tau tat' es
    (if ok then rest + 1 else rest, tatFinal)

/-- Count of unit-cost requests admitted by GCRA starting from initial `tat = 0`. -/
def countAccepted (t tau : UInt64) (events : List UInt64) : Nat :=
  (runGcraEvents t tau 0 events).1

/-- Pairwise adjacent relation `Chain'` on lists (monotone non-decreasing timestamp traces). -/
def Chain' {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => R x y ∧ Chain' R (y :: xs)

private theorem chain_le_trans {x : UInt64} {xs : List UInt64}
    (hchain : Chain' (· ≤ ·) (x :: xs)) :
    ∀ y ∈ x :: xs, x ≤ y := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy; subst hy; exact Nat.le_refl _
  | cons z zs ih =>
    intro y hy
    rcases hchain with ⟨hxz, htail⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact Nat.le_refl _
    · have hzy : z ≤ y := ih htail y (List.mem_cons.mpr hy')
      change x.toNat ≤ y.toNat
      have h1 : x.toNat ≤ z.toNat := hxz
      have h2 : z.toNat ≤ y.toNat := hzy
      omega

private theorem getLastBang_eq_getLast {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) :
    l.getLast! = l.getLast h := by
  cases l with
  | nil => exact absurd rfl h
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => exact ih b (List.cons_ne_nil _ _)

private theorem runGcra_bound (t tau : UInt64) :
    ∀ (events : List UInt64) (tat lo hi : UInt64),
      (∀ e ∈ events, lo ≤ e ∧ e ≤ hi) →
      (let (acc, tatFinal) := runGcraEvents t tau tat events
       (acc = 0 ∧ tatFinal = tat) ∨
       (acc ≥ 1 ∧ lo.toNat + acc * t.toNat ≤ tatFinal.toNat ∧
        tatFinal.toNat ≤ hi.toNat + tau.toNat ∧
        tat.toNat + acc * t.toNat ≤ tatFinal.toNat)) := by
  intro events
  induction events with
  | nil =>
    intro tat lo hi _
    exact Or.inl ⟨rfl, rfl⟩
  | cons e es ih =>
    intro tat lo hi hbounds
    have he := hbounds e (List.mem_cons_self _ _)
    have hes : ∀ x ∈ es, lo ≤ x ∧ x ≤ hi := fun x hx => hbounds x (List.mem_cons_of_mem _ hx)
    simp only [runGcraEvents]
    cases hstep : gcraStep t tau tat e 1 with
    | mk ok tat' =>
      have hrest := ih tat' lo hi hes
      cases hrun : runGcraEvents t tau tat' es with
      | mk rest tatFinal =>
        rw [hrun] at hrest
        simp only [hstep, hrun]
        cases ok with
        | false =>
          have htat_eq : tat' = tat := by
            unfold gcraStep at hstep
            cases hm : checkedMul64 t 1 <;> simp [hm] at hstep
            · exact hstep.symm
            · rename_i inc
              cases ha : checkedAdd64 (max tat e) inc <;> simp [ha] at hstep
              · exact hstep.symm
              · rename_i tat2
                by_cases hc : satSub64 tat2 tau ≤ e <;> simp [hc] at hstep
                exact hstep.symm
          subst htat_eq
          simpa using hrest
        | true =>
          have hsafe := gcra_overflow_safe t tau tat e 1 (by rw [hstep])
          rw [hstep] at hsafe
          dsimp only at hsafe
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [h1, Nat.mul_one] at hsafe
          have hlo : lo.toNat ≤ e.toNat := he.1
          have hhi : e.toNat ≤ hi.toNat := he.2
          simp only [↓reduceIte]
          rcases hrest with ⟨rfl, rfl⟩ | ⟨hacc, hlo_r, hhi_r, htat_r⟩
          · refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
            · simp; omega
            · omega
            · simp; omega
          · refine Or.inr ⟨by omega, ?_, ?_, ?_⟩
            · have : lo.toNat + (rest + 1) * t.toNat = (lo.toNat + t.toNat) + rest * t.toNat := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega
            · exact hhi_r
            · have : tat.toNat + (rest + 1) * t.toNat = (tat.toNat + t.toNat) + rest * t.toNat := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              omega

/-- Tight window rate bound over any non-decreasing timestamp sequence (`0..=u64::MAX`). -/
theorem gcra_window_rate_bound_tight (t tau : UInt64) (_ht : 0 < t.toNat) (events : List UInt64)
    (hmono : Chain' (· ≤ ·) events) :
    let accepted := countAccepted t tau events
    accepted ≥ 1 → accepted * t.toNat ≤ (events.getLast! - events.head!).toNat + tau.toNat := by
  intro accepted hacc
  cases events with
  | nil => simp [accepted, countAccepted, runGcraEvents] at hacc
  | cons first rest =>
    have hne : first :: rest ≠ [] := List.cons_ne_nil _ _
    have hhead : (first :: rest).head! = first := rfl
    have hlast_mem : (first :: rest).getLast! ∈ first :: rest := by
      rw [getLastBang_eq_getLast _ hne]
      exact List.getLast_mem hne
    have hlo_all : ∀ e ∈ first :: rest, first ≤ e := chain_le_trans hmono
    have hhi_all : ∀ e ∈ first :: rest, e ≤ (first :: rest).getLast! := by
      have hrev : ∀ (l : List UInt64) (h : l ≠ []),
          Chain' (· ≤ ·) l → ∀ e ∈ l, e ≤ l.getLast h := by
        intro l
        induction l with
        | nil => intro h; exact absurd rfl h
        | cons a as ih =>
          intro _ hch e he
          cases as with
          | nil =>
            simp at he; subst he; exact Nat.le_refl _
          | cons b bs =>
            rcases hch with ⟨hab, hbs⟩
            have hlast_eq : (a :: b :: bs).getLast (List.cons_ne_nil _ _) =
                (b :: bs).getLast (List.cons_ne_nil _ _) := rfl
            rw [hlast_eq]
            simp only [List.mem_cons] at he
            rcases he with rfl | he'
            · have hb_le := ih (List.cons_ne_nil _ _) hbs b (List.mem_cons_self _ _)
              change e.toNat ≤ ((b :: bs).getLast (List.cons_ne_nil _ _)).toNat
              have h1 : e.toNat ≤ b.toNat := hab
              have h2 : b.toNat ≤ ((b :: bs).getLast (List.cons_ne_nil _ _)).toNat := hb_le
              omega
            · exact ih (List.cons_ne_nil _ _) hbs e (List.mem_cons.mpr he')
      intro e he
      rw [getLastBang_eq_getLast _ hne]
      exact hrev (first :: rest) hne hmono e he
    have hfirst_le_last : first ≤ (first :: rest).getLast! := hlo_all _ hlast_mem
    have hsub : ((first :: rest).getLast! - first).toNat =
        (first :: rest).getLast!.toNat - first.toNat :=
      UInt64.toNat_sub_of_le _ _ hfirst_le_last
    have hb := runGcra_bound t tau (first :: rest) 0 first (first :: rest).getLast!
      (fun e he => ⟨hlo_all e he, hhi_all e he⟩)
    cases hrun : runGcraEvents t tau 0 (first :: rest) with
    | mk acc tatFinal =>
      rw [hrun] at hb
      have hacc_eq : accepted = acc := by simp [accepted, countAccepted, hrun]
      rw [hacc_eq] at hacc ⊢
      rcases hb with ⟨rfl, _⟩ | ⟨_, hlo_b, hhi_b, _⟩
      · omega
      · rw [hhead, hsub]
        have hle_fl : first.toNat ≤ (first :: rest).getLast!.toNat := hfirst_le_last
        omega

/-- Unordered window rate bound: holds for any list of timestamps within `[lo, hi]`
    regardless of arrival order (directly discharges concurrent CAS linearization in `AtomicGcra`). -/
theorem gcra_window_rate_bound_unordered (t tau lo hi : UInt64) (hle : lo ≤ hi)
    (events : List UInt64) (hbounds : ∀ e ∈ events, lo ≤ e ∧ e ≤ hi) :
    let accepted := countAccepted t tau events
    accepted ≥ 1 → accepted * t.toNat ≤ (hi - lo).toNat + tau.toNat := by
  intro accepted hacc
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat := UInt64.toNat_sub_of_le hi lo hle
  have hb := runGcra_bound t tau events 0 lo hi hbounds
  cases hrun : runGcraEvents t tau 0 events with
  | mk acc tatFinal =>
    rw [hrun] at hb
    have hacc_eq : accepted = acc := by simp [accepted, countAccepted, hrun]
    rw [hacc_eq] at hacc ⊢
    rcases hb with ⟨rfl, _⟩ | ⟨_, hlo_b, hhi_b, _⟩
    · omega
    · rw [hsub]
      have hle_nat : lo.toNat ≤ hi.toNat := hle
      omega

/-- Canonical GCRA window rate bound over any non-decreasing `UInt64` timestamp trace. -/
theorem gcra_window_rate_bound (t tau : UInt64) (ht : 0 < t.toNat) (events : List UInt64)
    (hmono : Chain' (· ≤ ·) events) :
    let accepted := countAccepted t tau events
    accepted ≥ 1 → (accepted - 1) * t.toNat ≤ (events.getLast! - events.head!).toNat + tau.toNat := by
  intro accepted hacc
  have htight := gcra_window_rate_bound_tight t tau ht events hmono hacc
  have hle : (accepted - 1) * t.toNat ≤ accepted * t.toNat :=
    Nat.mul_le_mul_right t.toNat (Nat.sub_le accepted 1)
  exact Nat.le_trans hle htight

/-- Fold weighted multi-cost GCRA steps over `(timestamp, cost)` pairs, returning
    `(total_accepted_cost, final_tat)`. -/
def runGcraWeightedEvents (t tau : UInt64) : UInt64 → List (UInt64 × UInt64) → Nat × UInt64
  | tat, [] => (0, tat)
  | tat, (now, cost) :: es =>
    let (ok, tat') := gcraStep t tau tat now cost
    let (restCost, tatFinal) := runGcraWeightedEvents t tau tat' es
    (if ok then restCost + cost.toNat else restCost, tatFinal)

/-- Total accepted weighted cell cost starting from initial `tat = 0`. -/
def countWeightedAccepted (t tau : UInt64) (events : List (UInt64 × UInt64)) : Nat :=
  (runGcraWeightedEvents t tau 0 events).1

private theorem gcraStep_false_tat {t tau tat now cost : UInt64}
    (h : (gcraStep t tau tat now cost).1 = false) :
    (gcraStep t tau tat now cost).2 = tat := by
  unfold gcraStep at h ⊢
  cases hm : checkedMul64 t cost with
  | none => rfl
  | some inc =>
    cases ha : checkedAdd64 (max tat now) inc with
    | none => simp [hm, ha]
    | some tat' =>
      simp only [hm, ha] at h ⊢
      by_cases hc : satSub64 tat' tau ≤ now
      · simp [hc] at h
      · simp [hc]

private theorem runGcraWeighted_bound (t tau : UInt64) :
    ∀ (events : List (UInt64 × UInt64)) (tat lo hi : UInt64),
      (∀ ev ∈ events, lo ≤ ev.1 ∧ ev.1 ≤ hi) →
      (let (accCost, tatFinal) := runGcraWeightedEvents t tau tat events
       tat.toNat ≤ tatFinal.toNat ∧
       (tatFinal = tat ∨ tatFinal.toNat ≤ hi.toNat + tau.toNat) ∧
       (accCost = 0 ∨
         (lo.toNat + accCost * t.toNat ≤ tatFinal.toNat ∧
          tat.toNat + accCost * t.toNat ≤ tatFinal.toNat))) := by
  intro events
  induction events with
  | nil =>
    intro tat lo hi _
    exact ⟨Nat.le_refl _, Or.inl rfl, Or.inl rfl⟩
  | cons ev es ih =>
    rcases ev with ⟨e, cost⟩
    intro tat lo hi hbounds
    have he := hbounds (e, cost) (List.mem_cons_self _ _)
    have hes : ∀ x ∈ es, lo ≤ x.1 ∧ x.1 ≤ hi := fun x hx => hbounds x (List.mem_cons_of_mem _ hx)
    simp only [runGcraWeightedEvents]
    cases hstep : gcraStep t tau tat e cost with
    | mk ok tat' =>
      have hrest := ih tat' lo hi hes
      cases hrun : runGcraWeightedEvents t tau tat' es with
      | mk restCost tatFinal =>
        rw [hrun] at hrest
        simp only [hstep, hrun]
        rcases hrest with ⟨htat'_le, hfin_hi, hrest_cost⟩
        cases ok with
        | false =>
          have htat_eq : tat' = tat := by
            have hf := gcraStep_false_tat (by rw [hstep])
            rw [hstep] at hf
            exact hf
          subst htat_eq
          simpa using And.intro htat'_le (And.intro hfin_hi hrest_cost)
        | true =>
          have hsafe := gcra_overflow_safe t tau tat e cost (by rw [hstep])
          rw [hstep] at hsafe
          dsimp only at hsafe
          have hlo : lo.toNat ≤ e.toNat := he.1
          have hhi : e.toNat ≤ hi.toNat := he.2
          have hmul_comm : cost.toNat * t.toNat = t.toNat * cost.toNat := Nat.mul_comm _ _
          have htat_le_tat' : tat.toNat ≤ tat'.toNat := by omega
          have htat'_hi : tat'.toNat ≤ hi.toNat + tau.toNat := by omega
          simp only [↓reduceIte]
          refine ⟨Nat.le_trans htat_le_tat' htat'_le, ?_, ?_⟩
          · rcases hfin_hi with rfl | hhi'
            · exact Or.inr htat'_hi
            · exact Or.inr hhi'
          · rcases hrest_cost with rfl | ⟨_, htat_r⟩
            · by_cases hc0 : cost.toNat = 0
              · exact Or.inl (by omega)
              · refine Or.inr ⟨?_, ?_⟩
                · simp only [Nat.zero_add]; rw [hmul_comm]; omega
                · simp only [Nat.zero_add]; rw [hmul_comm]; omega
            · refine Or.inr ⟨?_, ?_⟩
              · have hmul : (restCost + cost.toNat) * t.toNat =
                    restCost * t.toNat + t.toNat * cost.toNat := by
                  rw [Nat.add_mul, hmul_comm]
                omega
              · have hmul : (restCost + cost.toNat) * t.toNat =
                    restCost * t.toNat + t.toNat * cost.toNat := by
                  rw [Nat.add_mul, hmul_comm]
                omega

/-- Unordered weighted window rate bound: holds for any list of `(timestamp, cost)` requests
    within `[lo, hi]` regardless of arrival order (directly discharges weighted multi-cost
    concurrent CAS linearizations in `AtomicGcra`). -/
theorem gcra_weighted_window_rate_bound_unordered (t tau lo hi : UInt64) (hle : lo ≤ hi)
    (events : List (UInt64 × UInt64))
    (hbounds : ∀ ev ∈ events, lo ≤ ev.1 ∧ ev.1 ≤ hi) :
    countWeightedAccepted t tau events * t.toNat ≤ (hi - lo).toNat + tau.toNat := by
  have hsub : (hi - lo).toNat = hi.toNat - lo.toNat := UInt64.toNat_sub_of_le hi lo hle
  have hb := runGcraWeighted_bound t tau events 0 lo hi hbounds
  cases hrun : runGcraWeightedEvents t tau 0 events with
  | mk accCost tatFinal =>
    rw [hrun] at hb
    simp only [countWeightedAccepted, hrun]
    rcases hb with ⟨_, hfin_hi, hcost_b⟩
    rcases hcost_b with rfl | ⟨hlo_b, htat_b⟩
    · simp
    · rcases hfin_hi with rfl | hhi_b
      · have h0 : (0 : UInt64).toNat = 0 := rfl
        rw [h0] at htat_b
        omega
      · rw [hsub]
        have hle_nat : lo.toNat ≤ hi.toNat := hle
        omega

/-- Exact maximum number of cells currently admittable at `now_ns` without mutating TAT,
    matching Rust `gcra_remaining_cells_pure` bit-for-bit with zero `u128` and zero overflow. -/
def gcraRemainingCells (t_ns tau_ns tat_ns now_ns : UInt64) : UInt64 :=
  let base := max tat_ns now_ns
  let debt := base - now_ns
  if tau_ns < debt then
    0
  else
    let burstBudget := tau_ns - debt
    let horizonBudget := UInt64.ofNat u64MaxNat - base
    let availNs := min burstBudget horizonBudget
    availNs / t_ns

private theorem min_u64_toNat (a b : UInt64) : (min a b).toNat = min a.toNat b.toNat := by
  change (if a ≤ b then a else b).toNat = if a.toNat ≤ b.toNat then a.toNat else b.toNat
  by_cases h : a ≤ b
  · have h' : a.toNat ≤ b.toNat := h
    simp [h, h']
  · have h' : ¬ (a.toNat ≤ b.toNat) := h
    simp [h, h']

/-- Exactness of `gcraRemainingCells`: for every positive emission interval `t` (`0 < t.toNat`,
    matching Rust `NonZeroU64`) and positive `cost` (`0 < cost.toNat`), a request is admitted
    by `gcraStep` if and only if `cost ≤ gcraRemainingCells t tau tat now` across `0..=u64::MAX`. -/
theorem gcra_remaining_cells_exact (t tau tat now cost : UInt64)
    (ht : 0 < t.toNat) (hcost : 0 < cost.toNat) :
    (gcraStep t tau tat now cost).1 = true ↔ cost ≤ gcraRemainingCells t tau tat now := by
  have hmax_nat : (UInt64.ofNat u64MaxNat).toNat = UInt64.size - 1 := by decide
  have hbase_nat : (max tat now).toNat = max tat.toNat now.toNat := max_u64_toNat tat now
  have hnow_le_base : now ≤ max tat now := by
    change now.toNat ≤ (max tat now).toNat; rw [hbase_nat]; exact Nat.le_max_right _ _
  have hdebt_nat : (max tat now - now).toNat = (max tat now).toNat - now.toNat :=
    UInt64.toNat_sub_of_le _ _ hnow_le_base
  have hbase_le_max : max tat now ≤ UInt64.ofNat u64MaxNat := by
    change (max tat now).toNat ≤ (UInt64.ofNat u64MaxNat).toNat
    have hlt : (max tat now).toNat < UInt64.size := (max tat now).toBitVec.isLt
    omega
  have hhor_nat : (UInt64.ofNat u64MaxNat - max tat now).toNat =
      (UInt64.size - 1) - (max tat now).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hbase_le_max, hmax_nat]
  constructor
  · intro hall
    have hsafe := gcra_overflow_safe t tau tat now cost hall
    have htat'_lt : (gcraStep t tau tat now cost).2.toNat < UInt64.size :=
      (gcraStep t tau tat now cost).2.toBitVec.isLt
    have hdebt_le_tau : (max tat now - now).toNat ≤ tau.toNat := by omega
    have hnotlt : ¬ (tau < max tat now - now) := by
      change ¬ (tau.toNat < (max tat now - now).toNat); omega
    unfold gcraRemainingCells
    simp only [hnotlt, ↓reduceIte]
    have hle_dt : max tat now - now ≤ tau := by
      change (max tat now - now).toNat ≤ tau.toNat; exact hdebt_le_tau
    have hburst_nat : (tau - (max tat now - now)).toNat =
        tau.toNat - (max tat now - now).toNat := UInt64.toNat_sub_of_le _ _ hle_dt
    have havail_nat : (min (tau - (max tat now - now)) (UInt64.ofNat u64MaxNat - max tat now)).toNat =
        min (tau.toNat - (max tat now - now).toNat) ((UInt64.size - 1) - (max tat now).toNat) := by
      rw [min_u64_toNat, hburst_nat, hhor_nat]
    change cost.toNat ≤ (min (tau - (max tat now - now)) (UInt64.ofNat u64MaxNat - max tat now) / t).toNat
    rw [UInt64.toNat_div, havail_nat]
    rw [Nat.le_div_iff_mul_le ht]
    have hcomm : cost.toNat * t.toNat = t.toNat * cost.toNat := Nat.mul_comm _ _
    omega
  · intro hle_rem
    unfold gcraRemainingCells at hle_rem
    by_cases hlt_debt : tau < max tat now - now
    · simp only [hlt_debt, ↓reduceIte] at hle_rem
      have h0 : cost.toNat ≤ (0 : UInt64).toNat := hle_rem
      have hz : (0 : UInt64).toNat = 0 := rfl
      omega
    · simp only [hlt_debt, ↓reduceIte] at hle_rem
      have hdebt_le_tau : (max tat now - now).toNat ≤ tau.toNat := by
        have : ¬ (tau.toNat < (max tat now - now).toNat) := hlt_debt; omega
      have hle_dt : max tat now - now ≤ tau := by
        change (max tat now - now).toNat ≤ tau.toNat; exact hdebt_le_tau
      have hburst_nat : (tau - (max tat now - now)).toNat =
          tau.toNat - (max tat now - now).toNat := UInt64.toNat_sub_of_le _ _ hle_dt
      have havail_nat : (min (tau - (max tat now - now)) (UInt64.ofNat u64MaxNat - max tat now)).toNat =
          min (tau.toNat - (max tat now - now).toNat) ((UInt64.size - 1) - (max tat now).toNat) := by
        rw [min_u64_toNat, hburst_nat, hhor_nat]
      have hcost_div : cost.toNat ≤
          min (tau.toNat - (max tat now - now).toNat) ((UInt64.size - 1) - (max tat now).toNat) / t.toNat := by
        have h1 : cost.toNat ≤
            (min (tau - (max tat now - now)) (UInt64.ofNat u64MaxNat - max tat now) / t).toNat := hle_rem
        rwa [UInt64.toNat_div, havail_nat] at h1
      have hmul_le : cost.toNat * t.toNat ≤
          min (tau.toNat - (max tat now - now).toNat) ((UInt64.size - 1) - (max tat now).toNat) :=
        (Nat.le_div_iff_mul_le ht).mp hcost_div
      have hbase_lt : (max tat now).toNat < UInt64.size := (max tat now).toBitVec.isLt
      have hcomm : t.toNat * cost.toNat = cost.toNat * t.toNat := Nat.mul_comm _ _
      have hmul_lt : t.toNat * cost.toNat < UInt64.size := by omega
      have hmul_some : checkedMul64 t cost = some (t * cost) := by
        unfold checkedMul64; simp only [hmul_lt, ↓reduceIte]
      have hinc_nat : (t * cost).toNat = t.toNat * cost.toNat := by
        rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt hmul_lt
      have hadd_lt : (max tat now).toNat + (t * cost).toNat < UInt64.size := by
        rw [hinc_nat]; omega
      have hadd_some : checkedAdd64 (max tat now) (t * cost) = some (max tat now + t * cost) := by
        unfold checkedAdd64; simp only [hadd_lt, ↓reduceIte]
      have htat'_nat : (max tat now + t * cost).toNat = (max tat now).toNat + (t * cost).toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hadd_lt
      have hcond : satSub64 (max tat now + t * cost) tau ≤ now := by
        change (satSub64 (max tat now + t * cost) tau).toNat ≤ now.toNat
        rw [satSub64_toNat, htat'_nat, hinc_nat]
        omega
      unfold gcraStep
      simp [hmul_some, hadd_some, hcond]

end VerifiedRingbuf.Gcra
