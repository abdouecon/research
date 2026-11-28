import MFGExistence.RateCont

/-!
# Rate paths as models, and a smooth cutoff

Tools for the proof of Proposition 16 for the model (`Prop16Model.lean`).

* `Primitives.bandP`, `Model.ofRate`: with `a̲ = 0` every band is below the debt service ceiling,
  so every bounded measurable rate path is the rate path of a model with the economy `P`, in the
  band `[-B, B]`; `ofRate_r` (nothing is clipped when `|r| ≤ B`), `ofRate_sameEcon`.
* `exists_cutoff`: a continuously differentiable `ψ` with `ψ = 1` before `s₁`, `ψ = 0` after `s₂`
  and `0 ≤ ψ ≤ 1`.
* `hasDerivAt_primitive`, `continuous_primitive'`: the primitive `Δ(s) = ∫_{t₀}^s h` of a function
  continuous on `[0, T]` and bounded.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Primitives

/-- The economy `P` with the band `[-B, B]`, when `a̲ = 0` (every band is then below the debt
service ceiling) and `|r∞| ≤ B`. -/
noncomputable def bandP (P : Primitives) (habar : P.abar = 0) (B : ℝ) (hB : |P.rinf| ≤ B) :
    Primitives where
  y := P.y
  lam := P.lam
  ρ := P.ρ
  γ := P.γ
  abar := P.abar
  rinf := P.rinf
  T := P.T
  rlo := -B
  rhi := B
  hy1 := P.hy1
  hy12 := P.hy12
  hlam := P.hlam
  hγ := P.hγ
  hρ := P.hρ
  habar := P.habar
  hrinf := P.hrinf
  hrinfρ := P.hrinfρ
  hT := P.hT
  hlo := by have := neg_abs_le P.rinf; linarith
  hhi := by have := le_abs_self P.rinf; linarith
  hceil := by rw [habar, neg_zero, mul_zero]; exact P.hy1

lemma bandP_sameEcon (P : Primitives) (habar : P.abar = 0) (B : ℝ) (hB : |P.rinf| ≤ B) :
    (P.bandP habar B hB).SameEcon P :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Primitives

namespace Model

/-- **The model of the economy `P` with the rate path `r`**, clipped to the band `[-B, B]`. -/
noncomputable def ofRate (P : Primitives) (habar : P.abar = 0) (B : ℝ) (hB : |P.rinf| ≤ B)
    (r : ℝ → ℝ) (hr : Measurable r) : Model where
  toPrimitives := P.bandP habar B hB
  r := fun s => max (-B) (min B (r s))
  hr_meas := measurable_const.max (measurable_const.min hr)
  hr_lo := fun _ => le_max_left _ _
  hr_hi := fun _ => max_le (by have := abs_nonneg P.rinf; change -B ≤ B; linarith)
    (min_le_left _ _)

lemma ofRate_sameEcon (P : Primitives) (habar : P.abar = 0) (B : ℝ) (hB : |P.rinf| ≤ B)
    (r : ℝ → ℝ) (hr : Measurable r) : (ofRate P habar B hB r hr).toPrimitives.SameEcon P :=
  P.bandP_sameEcon habar B hB

lemma clip_eq {lo hi x : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) : max lo (min hi x) = x := by
  rw [min_eq_right h2, max_eq_right h1]

/-- Nothing is clipped when `|r| ≤ B`. -/
lemma ofRate_r {P : Primitives} {habar : P.abar = 0} {B : ℝ} {hB : |P.rinf| ≤ B}
    {r : ℝ → ℝ} {hr : Measurable r} (hb : ∀ s, |r s| ≤ B) : (ofRate P habar B hB r hr).r = r := by
  funext s
  exact clip_eq (abs_le.mp (hb s)).1 (abs_le.mp (hb s)).2

lemma ofRate_T {P : Primitives} {habar : P.abar = 0} {B : ℝ} {hB : |P.rinf| ≤ B}
    {r : ℝ → ℝ} {hr : Measurable r} : (ofRate P habar B hB r hr).T = P.T := rfl

lemma ofRate_abar {P : Primitives} {habar : P.abar = 0} {B : ℝ} {hB : |P.rinf| ≤ B}
    {r : ℝ → ℝ} {hr : Measurable r} : (ofRate P habar B hB r hr).abar = P.abar := rfl

lemma ofRate_rinf {P : Primitives} {habar : P.abar = 0} {B : ℝ} {hB : |P.rinf| ≤ B}
    {r : ℝ → ℝ} {hr : Measurable r} : (ofRate P habar B hB r hr).rinf = P.rinf := rfl

/-- Two models of the economy `P` with the same band have the same primitives. -/
lemma ofRate_prim {P : Primitives} {habar : P.abar = 0} {B : ℝ} {hB : |P.rinf| ≤ B}
    {r r' : ℝ → ℝ} {hr : Measurable r} {hr' : Measurable r'} :
    (ofRate P habar B hB r hr).toPrimitives = (ofRate P habar B hB r' hr').toPrimitives := rfl

/-- A model with the economy `P` and the same rate path as a model of `P` has its consumption
function. -/
lemma cfun_ofRate {P : Primitives} {habar : P.abar = 0} {B : ℝ} {hB : |P.rinf| ≤ B}
    {r : ℝ → ℝ} {hr : Measurable r} {M : Model} (hM : M.toPrimitives.SameEcon P)
    (hrM : (ofRate P habar B hB r hr).r = M.r) : (ofRate P habar B hB r hr).cfun = M.cfun :=
  cfun_congr_econ ((ofRate_sameEcon P habar B hB r hr).trans hM.symm) hrM

end Model

/-! ## A smooth cutoff -/

/-- **A continuously differentiable cutoff**: for `s₁ < s₂`, a function `ψ` with continuous
derivative `dψ`, equal to `1` before `s₁` and to `0` after `s₂`, with values in `[0, 1]`, and `dψ`
vanishes outside `(s₁, s₂)`. It is `1 - ∫_{s₁}^s φ / ∫_{s₁}^{s₂} φ` with the bump
`φ(u) = max(0, (u - s₁)(s₂ - u))`. -/
theorem exists_cutoff {s1 s2 : ℝ} (h12 : s1 < s2) :
    ∃ ψ dψ : ℝ → ℝ, Continuous dψ ∧ (∀ s, HasDerivAt ψ (dψ s) s) ∧ (∀ s, s ≤ s1 → ψ s = 1) ∧
      (∀ s, s2 ≤ s → ψ s = 0) ∧ (∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1) ∧ (∀ s, s ∉ Ioo s1 s2 → dψ s = 0) := by
  set φ : ℝ → ℝ := fun u => max 0 ((u - s1) * (s2 - u)) with hφ
  have hφc : Continuous φ := continuous_const.max
    ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => le_max_left _ _
  have hφout : ∀ u, u ∉ Ioo s1 s2 → φ u = 0 := fun u hu => by
    simp only [hφ]
    refine max_eq_left ?_
    rcases le_or_gt u s1 with h | h
    · have : s2 - u > 0 := by linarith
      nlinarith
    · have h2 : s2 ≤ u := by
        by_contra h2; push Not at h2; exact hu ⟨h, h2⟩
      nlinarith
  have hφpos : ∀ u ∈ Ioo s1 s2, 0 < φ u := fun u hu => by
    simp only [hφ]
    exact lt_max_of_lt_right (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))
  have hII : ∀ a b, IntervalIntegrable φ volume a b := fun a b => hφc.intervalIntegrable a b
  set Z := ∫ u in s1..s2, φ u with hZ
  have hZpos : 0 < Z := intervalIntegral.intervalIntegral_pos_of_pos_on (hII s1 s2) hφpos h12
  -- the integral of `φ` vanishes on intervals outside `(s₁, s₂)`
  have hzero : ∀ a b, (∀ u ∈ uIcc a b, u ∉ Ioo s1 s2) → ∫ u in a..b, φ u = 0 := fun a b hab => by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
    exact intervalIntegral.integral_congr fun u hu => hφout u (hab u hu)
  refine ⟨fun s => 1 - (∫ u in s1..s, φ u) / Z, fun s => -(φ s / Z),
    (hφc.div_const Z).neg, fun s => ?_, fun s hs => ?_, fun s hs => ?_, fun s => ?_,
    fun s hs => ?_⟩
  · have hd := (hφc.integral_hasStrictDerivAt s1 s).hasDerivAt
    have := (hd.div_const Z).const_sub 1
    simpa only [neg_div] using this
  · have : ∫ u in s1..s, φ u = 0 := hzero s1 s fun u hu h => by
      rw [uIcc_of_ge hs] at hu; linarith [hu.2, h.1]
    simp only [this, zero_div, sub_zero]
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hII s1 s2) (hII s2 s)
    have h2 : ∫ u in s2..s, φ u = 0 := hzero s2 s fun u hu h => by
      rw [uIcc_of_le hs] at hu; linarith [hu.1, h.2]
    simp only
    rw [← hsplit, h2, add_zero, ← hZ, div_self hZpos.ne', sub_self]
  · rcases le_or_gt s s1 with h | h
    · have : ∫ u in s1..s, φ u = 0 := hzero s1 s fun u hu h' => by
        rw [uIcc_of_ge h] at hu; linarith [hu.2, h'.1]
      simp only [this, zero_div, sub_zero]; norm_num
    · rcases le_or_gt s2 s with h' | h'
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hII s1 s2) (hII s2 s)
        have h2 : ∫ u in s2..s, φ u = 0 := hzero s2 s fun u hu h'' => by
          rw [uIcc_of_le h'] at hu; linarith [hu.1, h''.2]
        simp only
        rw [← hsplit, h2, add_zero, ← hZ, div_self hZpos.ne', sub_self]; norm_num
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals (hII s1 s) (hII s s2)
        have hA : 0 ≤ ∫ u in s1..s, φ u :=
          intervalIntegral.integral_nonneg h.le fun u _ => hφ0 u
        have hB : 0 ≤ ∫ u in s..s2, φ u :=
          intervalIntegral.integral_nonneg h'.le fun u _ => hφ0 u
        have hle : ∫ u in s1..s, φ u ≤ Z := by rw [hZ, ← hsplit]; linarith
        simp only
        constructor
        · rw [sub_nonneg, div_le_one hZpos]; exact hle
        · have : 0 ≤ (∫ u in s1..s, φ u) / Z := div_nonneg hA hZpos.le
          linarith
  · simp only [hφout s hs, zero_div, neg_zero]

/-! ## The primitive of a rate difference -/

/-- A function that is continuous on `[0, T]` and bounded is interval integrable everywhere. -/
lemma intervalIntegrable_of_bdd_meas {h : ℝ → ℝ} (hm : Measurable h) {H : ℝ}
    (hH : ∀ s, |h s| ≤ H) (a b : ℝ) : IntervalIntegrable h volume a b :=
  intervalIntegrable_of_bdd hm (B := H) (fun s => hH s) a b

/-- The primitive of a bounded measurable function is continuous. -/
lemma continuous_primitive' {h : ℝ → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ s, |h s| ≤ H)
    (t0 : ℝ) : Continuous fun s => ∫ u in t0..s, h u :=
  intervalIntegral.continuous_primitive (intervalIntegrable_of_bdd_meas hm hH) t0

/-- The primitive `Δ(s) = ∫_{t₀}^s h` of a bounded measurable function continuous at `s` has
derivative `h(s)` at `s`. -/
lemma hasDerivAt_primitive {h : ℝ → ℝ} (hm : Measurable h) {H : ℝ} (hH : ∀ s, |h s| ≤ H)
    (t0 : ℝ) {s : ℝ} (hs : ContinuousAt h s) :
    HasDerivAt (fun x => ∫ u in t0..x, h u) (h s) s :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_of_bdd_meas hm hH t0 s)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter hs

end MFG.Household
