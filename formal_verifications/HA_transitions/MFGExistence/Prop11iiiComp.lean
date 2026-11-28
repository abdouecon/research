import MFGExistence.Markov

/-!
# Proposition 11 (iii), first part: the compensator of the income switches

Dynkin's formula for the process `(a(t), j(t))` of a household (the proof of Proposition 11 (iii))
has two parts: the change of a test function along wealth between income switches, and the jumps
of the test function at the switches. This file proves the probabilistic part: the expected sum of
a predictable process over the switching dates is the expected integral of the process against
the switching intensity `λ_{j(s)}`.

On the canonical space of holding times, the `(k+1)`-th switch happens at `jt (k+1) ω`, after the
`k`-th holding interval `[jt k ω, jt (k+1) ω)`, on which the income state is `j xor (k mod 2)` and
the switching rate is `rate j k`. A process `G` is predictable (`PredProc`) when, on paths of the
canonical space, its value at `s` depends only on the history strictly before `s`
(`SameBefore`). Then (`comp_k`), for every `k`,
`E[G(τ_{k+1}) ; τ_{k+1} ≤ t] = E ∫_{[τ_k, τ_{k+1}) ∩ (-∞, t]} λ_{rate j k} G(s) ds`.

The proof integrates out one holding time at a time: the first holding time is exponential and
independent of the others (`P_eq_map_pcons`), the case `k = 0` is the computation
`∫ λ e^{-λx} g(x) 1{x ≤ t} dx = ∫_0^t λ g(s) P(x > s) ds`, and the case `k + 1` is the case `k` for
the chain started in the other state, with the process shifted by the first holding time.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Histories strictly before a date -/

/-- Two paths have the same history strictly before `s`: the income state agrees at every date of
`[0, s)`. -/
def SameBefore (s : ℝ) (ω ω' : Path) : Prop :=
  ∀ τ, 0 ≤ τ → τ < s → (njumps τ ω).bodd = (njumps τ ω').bodd

/-- A predictable process on the canonical space: on paths of the canonical space, its value at
a date `s > 0` depends only on the history strictly before `s`. -/
def PredProc (G : ℝ → Path → ℝ≥0∞) : Prop :=
  ∀ s, 0 < s → ∀ ω ω', Nice ω → Nice ω' → SameBefore s ω ω' → G s ω = G s ω'

lemma nice_pcons {x : ℝ} (hx : 0 < x) {ω : Path} (hω : Nice ω) : Nice (pcons x ω) := by
  refine ⟨fun k => ?_, fun z => ?_⟩
  · cases k with
    | zero => exact hx
    | succ k => exact hω.1 k
  · obtain ⟨n, hn⟩ := hω.2 (z - x)
    exact ⟨n + 1, by rw [jt_pcons]; linarith⟩

lemma njumps_pcons_of_lt {x τ : ℝ} (ω : Path) (hτ : τ < x) : njumps τ (pcons x ω) = 0 :=
  njumps_eq_zero_of_lt (by simpa using hτ)

lemma njumps_pcons_of_le {x τ : ℝ} (hx : 0 ≤ x) {ω : Path} (hω : Nice ω) (hτ : x ≤ τ) :
    njumps τ (pcons x ω) = njumps (τ - x) ω + 1 := by
  have hnn : ∀ k, 0 ≤ pcons x ω k := fun k => by
    cases k with
    | zero => exact hx
    | succ k => exact hω.nonneg k
  obtain ⟨h1, h2⟩ := hω.njumps_spec (sub_nonneg.mpr hτ)
  apply njumps_eq_of hnn
  · rw [jt_pcons]; linarith
  · rw [jt_pcons]; linarith

lemma state_pcons_of_lt {x τ : ℝ} (j : Bool) (ω : Path) (hτ : τ < x) :
    state j τ (pcons x ω) = j := by
  simp [state, njumps_pcons_of_lt ω hτ]

lemma state_pcons_of_le {x τ : ℝ} (hx : 0 ≤ x) (j : Bool) {ω : Path} (hω : Nice ω)
    (hτ : x ≤ τ) : state j τ (pcons x ω) = state (!j) (τ - x) ω := by
  simp only [state, njumps_pcons_of_le hx hω hτ, Nat.bodd_succ]
  cases j <;> cases (njumps (τ - x) ω).bodd <;> rfl

lemma sameBefore_pcons {x s : ℝ} (hx : 0 ≤ x) {ω ω' : Path} (hω : Nice ω) (hω' : Nice ω')
    (h : SameBefore s ω ω') : SameBefore (x + s) (pcons x ω) (pcons x ω') := by
  intro τ hτ0 hτs
  rcases lt_or_ge τ x with hτx | hτx
  · rw [njumps_pcons_of_lt ω hτx, njumps_pcons_of_lt ω' hτx]
  · rw [njumps_pcons_of_le hx hω hτx, njumps_pcons_of_le hx hω' hτx, Nat.bodd_succ,
      Nat.bodd_succ, h (τ - x) (sub_nonneg.mpr hτx) (by linarith)]

lemma sameBefore_pcons_pcons {x x' s : ℝ} (hx : s ≤ x) (hx' : s ≤ x') (ω ω' : Path) :
    SameBefore s (pcons x ω) (pcons x' ω') := by
  intro τ _ hτ
  rw [njumps_pcons_of_lt ω (lt_of_lt_of_le hτ hx), njumps_pcons_of_lt ω' (lt_of_lt_of_le hτ hx')]

/-- Shifting a predictable process by a positive first holding time keeps it predictable. -/
lemma PredProc.shift {G : ℝ → Path → ℝ≥0∞} (hG : PredProc G) {x : ℝ} (hx : 0 < x) :
    PredProc (fun s ω => G (x + s) (pcons x ω)) := fun s hs _ _ hω hω' h =>
  hG (x + s) (by linarith) _ _ (nice_pcons hx hω) (nice_pcons hx hω')
    (sameBefore_pcons hx.le hω hω' h)

/-! ## The compensator, one switch at a time -/

/-- The integrand of the compensator of the `(k+1)`-th switch: the rate `rk` times `G` on the
`k`-th holding interval, before `t`. -/
noncomputable def compInt (k : ℕ) (rk t : ℝ) (G : ℝ → Path → ℝ≥0∞) (ω : Path) (s : ℝ) : ℝ≥0∞ :=
  if jt k ω ≤ s ∧ s < jt (k + 1) ω ∧ s ≤ t then ENNReal.ofReal rk * G s ω else 0

/-- The value of `G` at the `(k+1)`-th switch, if it happens by `t`. -/
noncomputable def jumpVal (k : ℕ) (t : ℝ) (G : ℝ → Path → ℝ≥0∞) (ω : Path) : ℝ≥0∞ :=
  if jt (k + 1) ω ≤ t then G (jt (k + 1) ω) ω else 0

lemma measurable_compInt (k : ℕ) (rk t : ℝ) {G : ℝ → Path → ℝ≥0∞}
    (hGm : Measurable (Function.uncurry G)) :
    Measurable fun q : Path × ℝ => compInt k rk t G q.1 q.2 := by
  unfold compInt
  refine Measurable.ite ?_ (measurable_const.mul (hGm.comp measurable_swap)) measurable_const
  exact (measurableSet_le ((measurable_jt k).comp measurable_fst) measurable_snd).inter
    ((measurableSet_lt measurable_snd ((measurable_jt (k + 1)).comp measurable_fst)).inter
    (measurableSet_le measurable_snd measurable_const))

lemma measurable_jumpVal (k : ℕ) (t : ℝ) {G : ℝ → Path → ℝ≥0∞}
    (hGm : Measurable (Function.uncurry G)) : Measurable (jumpVal k t G) := by
  unfold jumpVal
  refine Measurable.ite (measurableSet_le (measurable_jt (k + 1)) measurable_const) ?_
    measurable_const
  exact hGm.comp ((measurable_jt (k + 1)).prodMk measurable_id)

namespace Primitives

variable (M : Primitives)

/-- Integrating out the first holding time. -/
lemma lintegral_P_pcons (j : Bool) {F : Path → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂(M.P j) =
      ∫⁻ x, ∫⁻ ω', F (pcons x ω') ∂(M.P (!j)) ∂(expMeasure (M.lam j)) := by
  have := isProbabilityMeasure_expMeasure (M.hlam j)
  rw [M.P_eq_map_pcons j, lintegral_map hF measurable_pcons,
    lintegral_prod (fun q : ℝ × Path => F (pcons q.1 q.2)) (hF.comp measurable_pcons).aemeasurable]

lemma ae_expMeasure_pos (j : Bool) : ∀ᵐ x ∂(expMeasure (M.lam j)), 0 < x := by
  have := isProbabilityMeasure_expMeasure (M.hlam j)
  rw [ae_iff]
  have e : {a : ℝ | ¬ 0 < a} = Iic 0 := by ext a; simp
  rw [e]
  exact expMeasure_Iic_zero (M.hlam j)

/-- `∫ g dExp(λ)` over `[0, t]` as an integral against the density. -/
lemma lintegral_expMeasure_ite (lam t : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (if x ≤ t then g x else 0) ∂(expMeasure lam) =
      ∫⁻ x, (if 0 ≤ x ∧ x ≤ t then ENNReal.ofReal (lam * exp (-(lam * x))) * g x else 0) := by
  have hm : Measurable fun x => if x ≤ t then g x else 0 :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) hg measurable_const
  rw [expMeasure_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _
    (measurable_exponentialPDF lam) hm]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rcases lt_or_ge x 0 with hx | hx
  · rw [exponentialPDF_of_neg hx, zero_mul, ite_eq_right (by intro h; linarith [h.1])]
  · rw [exponentialPDF_of_nonneg hx]
    by_cases hxt : x ≤ t
    · rw [ite_eq_left hxt, ite_eq_left ⟨hx, hxt⟩]
    · rw [ite_eq_right hxt, ite_eq_right (fun h => hxt h.2), mul_zero]

/-- **The compensator of the first switch.** -/
theorem comp_zero (j : Bool) (t : ℝ) {G : ℝ → Path → ℝ≥0∞}
    (hGm : Measurable (Function.uncurry G)) (hG : PredProc G) :
    ∫⁻ ω, jumpVal 0 t G ω ∂(M.P j) =
      ∫⁻ ω, ∫⁻ s, compInt 0 (M.rate j 0) t G ω s ∂volume ∂(M.P j) := by
  have hl := M.hlam j
  have := isProbabilityMeasure_expMeasure hl
  -- the integral over the holding times after the first switch
  set g : ℝ → ℝ≥0∞ := fun x => ∫⁻ ω', G x (pcons x ω') ∂(M.P (!j)) with hg
  have hGc : Measurable fun q : ℝ × Path => G q.1 (pcons q.1 q.2) :=
    hGm.comp (measurable_fst.prodMk measurable_pcons)
  have hgm : Measurable g := hGc.lintegral_prod_right'
  -- the left side
  have hL : ∫⁻ ω, jumpVal 0 t G ω ∂(M.P j) =
      ∫⁻ x, (if 0 ≤ x ∧ x ≤ t then
        ENNReal.ofReal (M.lam j * exp (-(M.lam j * x))) * g x else 0) := by
    rw [M.lintegral_P_pcons j (measurable_jumpVal 0 t hGm), ← lintegral_expMeasure_ite _ _ hgm]
    refine lintegral_congr fun x => ?_
    simp only [jumpVal, zero_add, jt_one, pcons_zero]
    by_cases hxt : x ≤ t
    · simp only [ite_eq_left hxt, hg]
    · simp only [ite_eq_right hxt, lintegral_zero]
  rw [hL]
  -- the right side: before the first switch, `G` does not depend on the switch date
  have hR1 : ∀ x, 0 < x → ∀ ω', Nice ω' →
      ∫⁻ s, compInt 0 (M.rate j 0) t G (pcons x ω') s =
        ∫⁻ s, (if 0 ≤ s ∧ s < x ∧ s ≤ t then
          ENNReal.ofReal (M.lam j) * G s (pcons s ω') else 0) := by
    intro x hx ω' hω'
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
      have : (volume : Measure ℝ) {0} = 0 := measure_singleton 0
      exact measure_eq_zero_iff_ae_notMem.mp this |>.mono fun s hs => hs
    refine lintegral_congr_ae ?_
    filter_upwards [hne] with s hs
    simp only [compInt, jt_zero, zero_add, jt_one, pcons_zero, M.rate_zero]
    by_cases hc : 0 ≤ s ∧ s < x ∧ s ≤ t
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hs0 : 0 < s := lt_of_le_of_ne hc.1 (Ne.symm hs)
      rw [hG s hs0 (pcons x ω') (pcons s ω') (nice_pcons hx hω') (nice_pcons hs0 hω')
        (sameBefore_pcons_pcons hc.2.1.le le_rfl ω' ω')]
    · rw [ite_eq_right hc, ite_eq_right hc]
  have hRm : Measurable fun ω => ∫⁻ s, compInt 0 (M.rate j 0) t G ω s :=
    (measurable_compInt 0 (M.rate j 0) t hGm).lintegral_prod_right'
  rw [M.lintegral_P_pcons j hRm]
  have hR2 : ∫⁻ x, ∫⁻ ω', ∫⁻ s, compInt 0 (M.rate j 0) t G (pcons x ω') s ∂volume
        ∂(M.P (!j)) ∂(expMeasure (M.lam j)) =
      ∫⁻ x, ∫⁻ ω', ∫⁻ s, (if 0 ≤ s ∧ s < x ∧ s ≤ t then
          ENNReal.ofReal (M.lam j) * G s (pcons s ω') else 0) ∂volume ∂(M.P (!j))
        ∂(expMeasure (M.lam j)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [M.ae_expMeasure_pos j] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [M.ae_nice (!j)] with ω' hω'
    exact hR1 x hx ω' hω'
  rw [hR2]
  -- exchange the order of integration
  have hF : Measurable fun q : (ℝ × Path) × ℝ =>
      (if 0 ≤ q.2 ∧ q.2 < q.1.1 ∧ q.2 ≤ t then
        ENNReal.ofReal (M.lam j) * G q.2 (pcons q.2 q.1.2) else 0) := by
    refine Measurable.ite ?_ (measurable_const.mul
      (hGc.comp (measurable_snd.prodMk measurable_fst.snd))) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst.fst).inter
      (measurableSet_le measurable_snd measurable_const))
  have e1 : ∀ x, ∫⁻ ω', ∫⁻ s, (if 0 ≤ s ∧ s < x ∧ s ≤ t then
          ENNReal.ofReal (M.lam j) * G s (pcons s ω') else 0) ∂volume ∂(M.P (!j)) =
        ∫⁻ s, (if 0 ≤ s ∧ s < x ∧ s ≤ t then ENNReal.ofReal (M.lam j) * g s else 0) := by
    intro x
    have hFx : Measurable fun q : Path × ℝ =>
        (if 0 ≤ q.2 ∧ q.2 < x ∧ q.2 ≤ t then
          ENNReal.ofReal (M.lam j) * G q.2 (pcons q.2 q.1) else 0) :=
      hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [lintegral_lintegral_swap hFx.aemeasurable]
    refine lintegral_congr fun s => ?_
    by_cases hc : 0 ≤ s ∧ s < x ∧ s ≤ t
    · simp only [ite_eq_left hc]
      have hm : Measurable fun ω : Path => G s (pcons s ω) :=
        hGm.comp (measurable_const.prodMk (measurable_pcons.comp
          (measurable_const.prodMk measurable_id)))
      rw [lintegral_const_mul _ hm]
    · simp only [ite_eq_right hc, lintegral_zero]
  simp only [e1]
  have hF2 : Measurable fun q : ℝ × ℝ =>
      (if 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.2 ≤ t then ENNReal.ofReal (M.lam j) * g q.2 else 0) := by
    refine Measurable.ite ?_ (measurable_const.mul (hgm.comp measurable_snd)) measurable_const
    exact (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_le measurable_snd measurable_const))
  rw [lintegral_lintegral_swap hF2.aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases hc : 0 ≤ s ∧ s ≤ t
  · rw [ite_eq_left hc]
    have e2 : ∀ x, (if 0 ≤ s ∧ s < x ∧ s ≤ t then ENNReal.ofReal (M.lam j) * g s else 0) =
        (Ioi s).indicator (fun _ => ENNReal.ofReal (M.lam j) * g s) x := by
      intro x
      by_cases hx : s < x
      · rw [ite_eq_left ⟨hc.1, hx, hc.2⟩, indicator_of_mem (mem_Ioi.mpr hx)]
      · rw [ite_eq_right (fun h => hx h.2.1), indicator_of_notMem (fun h => hx (mem_Ioi.mp h))]
    simp only [e2]
    rw [lintegral_indicator_const measurableSet_Ioi, expMeasure_Ioi hl hc.1,
      ENNReal.ofReal_mul hl.le]
    ring
  · rw [ite_eq_right hc]
    have h0 : ∀ x, (if 0 ≤ s ∧ s < x ∧ s ≤ t then ENNReal.ofReal (M.lam j) * g s else 0) = 0 :=
      fun x => ite_eq_right fun h => hc ⟨h.1, h.2.2⟩
    simp only [h0, lintegral_zero]

/-- **The compensator of the switches**, one switch at a time: for a predictable process `G`,
`E[G(τ_{k+1}) ; τ_{k+1} ≤ t] = E ∫_{[τ_k, τ_{k+1}) ∩ (-∞, t]} λ G(s) ds`, where `λ = rate j k` is
the switching rate on the `k`-th holding interval. -/
theorem comp_k (k : ℕ) : ∀ (j : Bool) (t : ℝ) {G : ℝ → Path → ℝ≥0∞},
    Measurable (Function.uncurry G) → PredProc G →
    ∫⁻ ω, jumpVal k t G ω ∂(M.P j) =
      ∫⁻ ω, ∫⁻ s, compInt k (M.rate j k) t G ω s ∂volume ∂(M.P j) := by
  induction k with
  | zero => intro j t G hGm hG; exact M.comp_zero j t hGm hG
  | succ k ih =>
    intro j t G hGm hG
    have hRm : Measurable fun ω => ∫⁻ s, compInt (k + 1) (M.rate j (k + 1)) t G ω s :=
      (measurable_compInt (k + 1) _ t hGm).lintegral_prod_right'
    rw [M.lintegral_P_pcons j (measurable_jumpVal (k + 1) t hGm), M.lintegral_P_pcons j hRm]
    refine lintegral_congr_ae ?_
    filter_upwards [M.ae_expMeasure_pos j] with x hx
    -- the process after the first switch, in the time of the chain started in the other state
    have hGxm : Measurable (Function.uncurry fun s ω => G (x + s) (pcons x ω)) :=
      hGm.comp ((measurable_const.add measurable_fst).prodMk
        (measurable_pcons.comp (measurable_const.prodMk measurable_snd)))
    have hIH := ih (!j) (t - x) hGxm (hG.shift hx)
    have eL : ∀ ω', jumpVal (k + 1) t G (pcons x ω') =
        jumpVal k (t - x) (fun s ω => G (x + s) (pcons x ω)) ω' := by
      intro ω'
      simp only [jumpVal, jt_pcons]
      by_cases h : jt (k + 1) ω' ≤ t - x
      · rw [ite_eq_left (by linarith), ite_eq_left h]
      · rw [ite_eq_right (by intro h'; exact h (by linarith)), ite_eq_right h]
    have eR : ∀ ω', ∫⁻ s, compInt (k + 1) (M.rate j (k + 1)) t G (pcons x ω') s =
        ∫⁻ s, compInt k (M.rate (!j) k) (t - x) (fun s ω => G (x + s) (pcons x ω)) ω' s := by
      intro ω'
      rw [← lintegral_add_left_eq_self
        (fun s => compInt (k + 1) (M.rate j (k + 1)) t G (pcons x ω') s) x]
      refine lintegral_congr fun s => ?_
      simp only [compInt, jt_pcons, M.rate_bnot]
      by_cases h : jt k ω' ≤ s ∧ s < jt (k + 1) ω' ∧ s ≤ t - x
      · rw [ite_eq_left ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩,
          ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right]
        rintro ⟨h1, h2, h3⟩
        exact h ⟨by linarith, by linarith, by linarith⟩
    simp only [eL, eR]
    exact hIH

/-- On a path of the canonical space, exactly one holding interval contains a date `s ≥ 0`: the
`njumps s ω`-th, on which the income state is `state j s ω`. -/
lemma tsum_compInt {ω : Path} (hω : Nice ω) (j : Bool) (t : ℝ) (G : ℕ → ℝ → Path → ℝ≥0∞)
    (s : ℝ) :
    ∑' k, compInt k (M.rate j k) t (G k) ω s =
      if 0 ≤ s ∧ s ≤ t then ENNReal.ofReal (M.lam (state j s ω)) * G (njumps s ω) s ω
      else 0 := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [ite_eq_right (fun h => by linarith [h.1])]
    refine tsum_eq_zero_iff.mpr fun k => ite_eq_right fun h => ?_
    have := jt_mono hω.nonneg (Nat.zero_le k)
    simp only [jt_zero] at this
    linarith [h.1]
  rw [tsum_eq_single (njumps s ω)]
  · obtain ⟨h1, h2⟩ := hω.njumps_spec hs
    simp only [compInt, rate, state]
    by_cases hst : s ≤ t
    · rw [ite_eq_left ⟨h1, h2, hst⟩, ite_eq_left ⟨hs, hst⟩]
    · rw [ite_eq_right (fun h => hst h.2.2), ite_eq_right (fun h => hst h.2)]
  · intro k hk
    refine ite_eq_right fun h => hk ?_
    exact (njumps_eq_of hω.nonneg h.1 h.2.1).symm

/-- **The compensator of the switches**, summed over the switches: for predictable processes
`G k` (the value at the `(k+1)`-th switch), `E Σ_k G_k(τ_{k+1}) 1{τ_{k+1} ≤ t}` is
`E ∫_0^t λ_{j(s)} G_{N(s)}(s) ds`, where `N(s)` is the number of switches by `s`. -/
theorem comp_tsum (j : Bool) (t : ℝ) {G : ℕ → ℝ → Path → ℝ≥0∞}
    (hGm : ∀ k, Measurable (Function.uncurry (G k))) (hG : ∀ k, PredProc (G k)) :
    ∑' k, ∫⁻ ω, jumpVal k t (G k) ω ∂(M.P j) =
      ∫⁻ ω, ∫⁻ s, (if 0 ≤ s ∧ s ≤ t then
        ENNReal.ofReal (M.lam (state j s ω)) * G (njumps s ω) s ω else 0) ∂volume ∂(M.P j) := by
  simp only [fun k => M.comp_k k j t (hGm k) (hG k)]
  rw [← lintegral_tsum fun k =>
    ((measurable_compInt k (M.rate j k) t (hGm k)).lintegral_prod_right').aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [M.ae_nice j] with ω hω
  rw [← lintegral_tsum (f := fun k s => compInt k (M.rate j k) t (G k) ω s) fun k =>
    ((measurable_compInt k (M.rate j k) t (hGm k)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable]
  exact lintegral_congr fun s => M.tsum_compInt hω j t G s

end Primitives

/-- On a path of the canonical space, the switches by `t ≥ 0` are the first `njumps t ω`. -/
lemma jt_succ_le_iff {ω : Path} (hω : Nice ω) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    jt (k + 1) ω ≤ t ↔ k < njumps t ω := by
  obtain ⟨h1, h2⟩ := hω.njumps_spec ht
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have := jt_mono hω.nonneg (Nat.succ_le_succ hk)
    linarith
  · intro hk
    exact le_trans (jt_mono hω.nonneg (Nat.succ_le_of_lt hk)) h1

/-- The sum over the switches by `t` as a sum over all switches. -/
lemma tsum_jumpVal {ω : Path} (hω : Nice ω) {t : ℝ} (ht : 0 ≤ t) (G : ℕ → ℝ → Path → ℝ≥0∞) :
    ∑' k, jumpVal k t (G k) ω = ∑ k ∈ Finset.range (njumps t ω), G k (jt (k + 1) ω) ω := by
  rw [tsum_eq_sum (s := Finset.range (njumps t ω))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    exact ite_eq_left ((jt_succ_le_iff hω ht k).mpr (Finset.mem_range.mp hk))
  · intro k hk
    exact ite_eq_right fun h => hk (Finset.mem_range.mpr ((jt_succ_le_iff hω ht k).mp h))

end MFG.Household
