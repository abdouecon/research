import MFGExistence.Prop11iFloor

/-!
# Proposition 11 (i): differentiability of the value function and the first order condition

The proof of Proposition 11 (i): "For `|h|` small, the plan that adds `h e^{R(t,s)}/τ` to
consumption on `[t, t+τ]` is then feasible from `a + h` and coincides with the optimal plan
afterwards, so its value `W(h)` is a differentiable function with `W(h) ≤ v_j(a+h, t)` and
`W(0) = v_j(a, t)`. A concave function with a differentiable minorant that touches it at a point
is differentiable there."

* `pertPlan t τ h c`: the plan that consumes `h e^{R(t,t+σ)}/τ` more on `[0, τ]`
  (`wealth_pertPlan`: from `a + h` its wealth is that of `c` from `a`, plus
  `e^{R(t,t+σ)} h (1 - min(σ,τ)/τ)`);
* `prop11_i_differentiable`: for `t ∈ [0, T)` and `a > a̲`, `a ↦ v_j(a, t)` is differentiable at
  `a`, and for every small `τ > 0` its derivative is
  `(1/τ) E ∫₀^τ e^{-ρσ + R(t,t+σ)} u'(c*(σ)) dσ` for the optimal plan `c*` from `(a, j, t)`;
* `vderiv`, `cfun`: the marginal value `∂ₐ v_j(a, t)` and the consumption function
  `c_j(a, t) = (u')⁻¹(∂ₐ v_j(a, t))`; `vderiv_pos`, `util_deriv_cfun`;
* `foc_ae`: the first order condition, `E[e^{-ρσ + R(t,t+σ)} u'(c*(σ))] = ∂ₐ v_j(a, t)` for almost
  every `σ ∈ [0, τ₀]`, and `foc_limit`: `(1/τ) E ∫₀^τ u'(c*) → ∂ₐ v_j(a, t)` as `τ → 0`, the
  condition `u'(c*(t)) = ∂ₐ v_j(a, t)` at the starting date.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-! ## The perturbation -/

lemma abs_Dt_le {t σ : ℝ} (hσ : 0 ≤ σ) : |M.Dt t σ| ≤ M.rhat * σ := by
  have h := M.R_lip (t + σ) t
  rw [show t + σ - t = σ by ring, abs_of_nonneg hσ] at h
  exact h

/-- The extra consumption per unit of extra wealth: `e^{R(t, t+σ)}/τ` on `[0, τ]`. -/
noncomputable def pertW (t τ σ : ℝ) : ℝ := (Icc 0 τ).indicator (fun s => exp (M.Dt t s) / τ) σ

/-- The plan that consumes `h e^{R(t, t+σ)}/τ` more than `c` on `[0, τ]`, kept nonnegative. -/
noncomputable def pertPlan (t τ h : ℝ) (c : ℝ → Path → ℝ) : ℝ → Path → ℝ :=
  fun σ ω => max (c σ ω + h * M.pertW t τ σ) 0

lemma measurable_pertW (t τ : ℝ) : Measurable (M.pertW t τ) :=
  (((M.continuous_Dt t).rexp.div_const τ).measurable).indicator measurableSet_Icc

lemma pertW_nonneg (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (σ : ℝ) : 0 ≤ M.pertW t τ σ := by
  unfold pertW; exact indicator_nonneg (fun s _ => div_nonneg (exp_pos _).le hτ.le) σ

lemma pertW_le (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (σ : ℝ) : M.pertW t τ σ ≤ exp (M.rhat * τ) / τ := by
  unfold pertW
  by_cases hσ : σ ∈ Icc 0 τ
  · rw [indicator_of_mem hσ]
    refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) hτ.le
    exact le_trans (le_abs_self _) (le_trans (M.abs_Dt_le hσ.1)
      (mul_le_mul_of_nonneg_left hσ.2 M.rhat_nonneg))
  · rw [indicator_of_notMem hσ]; positivity

lemma pertW_of_notMem (t : ℝ) {τ σ : ℝ} (hσ : σ ∉ Icc 0 τ) : M.pertW t τ σ = 0 := by
  unfold pertW; rw [indicator_of_notMem hσ]

lemma exp_neg_Dt_mul_pertW (t τ s : ℝ) :
    exp (-M.Dt t s) * M.pertW t τ s = (Icc 0 τ).indicator (fun _ => 1 / τ) s := by
  unfold pertW
  by_cases hs : s ∈ Icc 0 τ
  · rw [indicator_of_mem hs, indicator_of_mem hs, mul_div_assoc', ← exp_add, neg_add_cancel,
      exp_zero]
  · rw [indicator_of_notMem hs, indicator_of_notMem hs, mul_zero]

lemma integrable_exp_neg_Dt_mul_pertW (t : ℝ) {τ : ℝ} (u w : ℝ) :
    IntervalIntegrable (fun s => exp (-M.Dt t s) * M.pertW t τ s) volume u w := by
  have e : (fun s => exp (-M.Dt t s) * M.pertW t τ s) = (Icc 0 τ).indicator (fun _ => 1 / τ) :=
    funext (M.exp_neg_Dt_mul_pertW t τ)
  rw [e]
  refine Integrable.intervalIntegrable ?_
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

/-- The perturbation adds exactly one unit of wealth at date-`t` prices over `[0, τ]`. -/
lemma integral_pertW (t : ℝ) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ) :
    ∫ s in (0:ℝ)..σ, exp (-M.Dt t s) * M.pertW t τ s = min σ τ / τ := by
  have e : (fun s => exp (-M.Dt t s) * M.pertW t τ s) = (Icc 0 τ).indicator (fun _ => 1 / τ) :=
    funext (M.exp_neg_Dt_mul_pertW t τ)
  rw [e, intervalIntegral.integral_of_le hσ, setIntegral_indicator measurableSet_Icc]
  have hset : Ioc 0 σ ∩ Icc 0 τ = Ioc 0 (min σ τ) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2⟩, h1.le, h4⟩
  rw [hset, setIntegral_const, Real.volume_real_Ioc_of_le (le_min hσ hτ.le), smul_eq_mul,
    sub_zero]
  ring

lemma isPlan_pertPlan (t τ h : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) :
    IsPlan (M.pertPlan t τ h c) := by
  refine ⟨?_, fun σ ω => le_max_right _ _, fun σ hσ ω ω' hn hn' hs => ?_⟩
  · change Measurable fun p : ℝ × Path => max (c p.1 p.2 + h * M.pertW t τ p.1) 0
    exact (hc.meas.add (measurable_const.mul ((M.measurable_pertW t τ).comp measurable_fst))).max
      measurable_const
  · unfold pertPlan; rw [hc.adapted σ hσ ω ω' hn hn' hs]

lemma pertPlan_zero (t τ : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) : M.pertPlan t τ 0 c = c := by
  funext σ ω; simp [pertPlan, max_eq_left (hc.nonneg σ ω)]

lemma pertPlan_of_notMem (t τ h : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) {σ : ℝ}
    (hσ : σ ∉ Icc 0 τ) (ω : Path) : M.pertPlan t τ h c σ ω = c σ ω := by
  simp [pertPlan, M.pertW_of_notMem t hσ, max_eq_left (hc.nonneg σ ω)]

/-- Above a floor `c̲`, the perturbation is exact when `|h| e^{r̂τ}/τ ≤ c̲/2`. -/
lemma pertPlan_of_floor (t : ℝ) {τ h cl : ℝ} (hτ : 0 < τ) {c : ℝ → Path → ℝ} {σ : ℝ}
    {ω : Path} (hcl : cl ≤ c σ ω) (hcl0 : 0 < cl)
    (hh : |h| * (exp (M.rhat * τ) / τ) ≤ cl / 2) :
    M.pertPlan t τ h c σ ω = c σ ω + h * M.pertW t τ σ ∧
      cl / 2 ≤ c σ ω + h * M.pertW t τ σ := by
  have hw0 := M.pertW_nonneg t hτ σ
  have hw1 := M.pertW_le t hτ σ
  have habs : |h * M.pertW t τ σ| ≤ cl / 2 := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact le_trans (mul_le_mul_of_nonneg_left hw1 (abs_nonneg h)) hh
  have hlow : cl / 2 ≤ c σ ω + h * M.pertW t τ σ := by
    have := neg_abs_le (h * M.pertW t τ σ); linarith
  exact ⟨max_eq_left (by linarith), hlow⟩

/-- **Wealth under the perturbation.** If the perturbation is exact on `[0, H]`, then from `a + h`
its wealth is the wealth of `c` from `a` plus `e^{R(t,t+σ)} h (1 - min(σ,τ)/τ)`. -/
lemma wealth_pertPlan {t a h τ H : ℝ} (hτ : 0 < τ) {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hI : IntervalIntegrable (fun s => c s ω) volume 0 H)
    (hae : ∀ᵐ s ∂(volume.restrict (Icc 0 H)),
      M.pertPlan t τ h c s ω = c s ω + h * M.pertW t τ s)
    {σ : ℝ} (hσ : σ ∈ Icc 0 H) :
    wealth M.y (M.Dt t) (a + h) j (M.pertPlan t τ h c) σ ω =
      wealth M.y (M.Dt t) a j c σ ω + exp (M.Dt t σ) * (h * (1 - min σ τ / τ)) := by
  have hae' : ∀ᵐ s ∂volume, s ∈ uIoc 0 σ →
      exp (-M.Dt t s) * (M.y (state j s ω) - M.pertPlan t τ h c s ω) =
        exp (-M.Dt t s) * (M.y (state j s ω) - c s ω) - h * (exp (-M.Dt t s) * M.pertW t τ s) := by
    have := (ae_restrict_iff' measurableSet_Icc).mp hae
    filter_upwards [this] with s hs hsI
    rw [uIoc_of_le hσ.1] at hsI
    rw [hs ⟨hsI.1.le, le_trans hsI.2 hσ.2⟩]; ring
  have hcong := intervalIntegral.integral_congr_ae hae'
  have hI1 := M.intervalIntegrable_wealth_t (t := t) (j := j) hσ hI
  have hI2 := M.integrable_exp_neg_Dt_mul_pertW t (τ := τ) 0 σ
  unfold wealth
  rw [hcong, intervalIntegral.integral_sub hI1 (hI2.const_mul h),
    intervalIntegral.integral_const_mul, M.integral_pertW t hτ hσ.1]
  ring

/-! ## The value of the perturbed plan -/

/-- The change in discounted utility from the perturbation. -/
noncomputable def pertGain (t τ h : ℝ) (c : ℝ → Path → ℝ) (p : ℝ × Path) : ℝ :=
  M.run (M.pertPlan t τ h c) p - M.run c p

/-- The derivative of the gain: `e^{-ρσ} u'(c + h w) w`. -/
noncomputable def pertGain' (t τ h : ℝ) (c : ℝ → Path → ℝ) (p : ℝ × Path) : ℝ :=
  exp (-(M.ρ * p.1)) * ((c p.1 p.2 + h * M.pertW t τ p.1) ^ (-M.γ) * M.pertW t τ p.1)

lemma pertGain_of_notMem (t τ h : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) {p : ℝ × Path}
    (hp : p.1 ∉ Icc 0 τ) : M.pertGain t τ h c p = 0 := by
  unfold pertGain Primitives.run; rw [M.pertPlan_of_notMem t τ h hc hp]; ring

/-- On the floor, the gain is differentiable in `h` with derivative `pertGain'`. -/
lemma hasDerivAt_pertGain (t : ℝ) {τ cl : ℝ} (hτ : 0 < τ) (hcl0 : 0 < cl) {c : ℝ → Path → ℝ}
    (hc : IsPlan c) {p : ℝ × Path} (hfl : p.1 ∈ Icc 0 τ → cl ≤ c p.1 p.2) {h : ℝ}
    (hh : |h| < cl * τ * exp (-(M.rhat * τ)) / 2) :
    HasDerivAt (fun h' => M.pertGain t τ h' c p) (M.pertGain' t τ h c p) h := by
  by_cases hp : p.1 ∈ Icc 0 τ
  · have hcl := hfl hp
    -- near `h`, the perturbation is exact and stays above `c̲/2`
    have hbound : ∀ h' : ℝ, |h'| < cl * τ * exp (-(M.rhat * τ)) / 2 →
        |h'| * (exp (M.rhat * τ) / τ) ≤ cl / 2 := by
      intro h' hh'
      have h1 : |h'| * (exp (M.rhat * τ) / τ) ≤
          (cl * τ * exp (-(M.rhat * τ)) / 2) * (exp (M.rhat * τ) / τ) :=
        mul_le_mul_of_nonneg_right hh'.le (div_nonneg (exp_pos _).le hτ.le)
      have h2 : (cl * τ * exp (-(M.rhat * τ)) / 2) * (exp (M.rhat * τ) / τ) = cl / 2 := by
        have e : (cl * τ * exp (-(M.rhat * τ)) / 2) * (exp (M.rhat * τ) / τ) =
            (cl / 2) * (exp (-(M.rhat * τ)) * exp (M.rhat * τ)) * (τ / τ) := by ring
        rw [e, ← exp_add, neg_add_cancel, exp_zero, div_self hτ.ne']; ring
      linarith
    have hopen : IsOpen {h' : ℝ | |h'| < cl * τ * exp (-(M.rhat * τ)) / 2} :=
      isOpen_lt continuous_abs continuous_const
    have hev : (fun h' => M.pertGain t τ h' c p) =ᶠ[𝓝 h]
        fun h' => exp (-(M.ρ * p.1)) * (util M.γ (c p.1 p.2 + h' * M.pertW t τ p.1) -
          util M.γ (c p.1 p.2)) := by
      filter_upwards [hopen.mem_nhds hh] with h' hh'
      unfold pertGain Primitives.run
      rw [(M.pertPlan_of_floor t hτ hcl hcl0 (hbound h' hh')).1]
      ring
    have hpos := (M.pertPlan_of_floor t hτ hcl hcl0 (hbound h hh)).2
    have hcpos : 0 < c p.1 p.2 + h * M.pertW t τ p.1 := by linarith
    have hlin : HasDerivAt (fun h' => c p.1 p.2 + h' * M.pertW t τ p.1) (M.pertW t τ p.1) h := by
      simpa using (hasDerivAt_id h).mul_const (M.pertW t τ p.1) |>.const_add (c p.1 p.2)
    have hu := (hasDerivAt_util (γ := M.γ) hcpos).comp h hlin
    have hd := (hu.sub_const (util M.γ (c p.1 p.2))).const_mul (exp (-(M.ρ * p.1)))
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    unfold pertGain'; ring
  · have e : (fun h' => M.pertGain t τ h' c p) = fun _ => 0 :=
      funext fun h' => M.pertGain_of_notMem t τ h' hc hp
    rw [e]
    have : M.pertGain' t τ h c p = 0 := by unfold pertGain'; rw [M.pertW_of_notMem t hp]; ring
    rw [this]
    exact hasDerivAt_const h 0

/-- On the floor, the gain is bounded by `|h| e^{r̂τ}/τ (c̲/2)^{-γ}`. -/
lemma abs_pertGain_le (t : ℝ) {τ cl : ℝ} (hτ : 0 < τ) (hcl0 : 0 < cl) {c : ℝ → Path → ℝ}
    (hc : IsPlan c) {p : ℝ × Path} (hp0 : 0 ≤ p.1) (hfl : p.1 ∈ Icc 0 τ → cl ≤ c p.1 p.2) {h : ℝ}
    (hh : |h| * (exp (M.rhat * τ) / τ) ≤ cl / 2) :
    |M.pertGain t τ h c p| ≤ |h| * (exp (M.rhat * τ) / τ) * (cl / 2) ^ (-M.γ) := by
  have hB : 0 ≤ |h| * (exp (M.rhat * τ) / τ) * (cl / 2) ^ (-M.γ) := by positivity
  by_cases hp : p.1 ∈ Icc 0 τ
  · have hcl := hfl hp
    obtain ⟨e, hlow⟩ := M.pertPlan_of_floor t hτ hcl hcl0 hh
    set w := M.pertW t τ p.1
    set x := c p.1 p.2
    have hw0 := M.pertW_nonneg t hτ p.1
    have hw1 := M.pertW_le t hτ p.1
    have hx : cl / 2 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < x + h * w := by linarith
    have hm : |h * w| ≤ |h| * (exp (M.rhat * τ) / τ) := by
      rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_mul_of_nonneg_left hw1 (abs_nonneg h)
    have hK1 : x ^ (-M.γ) ≤ (cl / 2) ^ (-M.γ) :=
      rpow_le_rpow_of_nonpos (by linarith) hx (by linarith [M.hγ])
    have hK2 : (x + h * w) ^ (-M.γ) ≤ (cl / 2) ^ (-M.γ) :=
      rpow_le_rpow_of_nonpos (by linarith) hlow (by linarith [M.hγ])
    have t1 := util_le_tangent M.hγ hx0 hy0.le (fun _ => hy0)
    have t2 := util_le_tangent M.hγ hy0 hx0.le (fun _ => hx0)
    have hK0 : 0 ≤ (cl / 2) ^ (-M.γ) := (rpow_pos_of_pos (by linarith) _).le
    have hx1 : 0 ≤ x ^ (-M.γ) := (rpow_pos_of_pos hx0 _).le
    have hy1 : 0 ≤ (x + h * w) ^ (-M.γ) := (rpow_pos_of_pos hy0 _).le
    have hexp : exp (-(M.ρ * p.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
    have hexp0 := exp_pos (-(M.ρ * p.1))
    unfold pertGain Primitives.run
    rw [e]
    have hdiff : |util M.γ (x + h * w) - util M.γ x| ≤ (cl / 2) ^ (-M.γ) * |h * w| := by
      rw [abs_le]
      constructor
      · have a1 : -((cl / 2) ^ (-M.γ) * |h * w|) ≤ (x + h * w) ^ (-M.γ) * (h * w) := by
          have := abs_le.mp (show |(x + h * w) ^ (-M.γ) * (h * w)| ≤ (cl / 2) ^ (-M.γ) * |h * w|
            by rw [abs_mul, abs_of_nonneg hy1]; exact mul_le_mul_of_nonneg_right hK2 (abs_nonneg _))
          exact this.1
        have : util M.γ x ≤ util M.γ (x + h * w) + (x + h * w) ^ (-M.γ) * (x - (x + h * w)) := t2
        nlinarith
      · have a1 : x ^ (-M.γ) * (h * w) ≤ (cl / 2) ^ (-M.γ) * |h * w| := by
          have := abs_le.mp (show |x ^ (-M.γ) * (h * w)| ≤ (cl / 2) ^ (-M.γ) * |h * w|
            by rw [abs_mul, abs_of_nonneg hx1]; exact mul_le_mul_of_nonneg_right hK1 (abs_nonneg _))
          exact this.2
        have : util M.γ (x + h * w) ≤ util M.γ x + x ^ (-M.γ) * (x + h * w - x) := t1
        nlinarith
    calc |exp (-(M.ρ * p.1)) * util M.γ (x + h * w) - exp (-(M.ρ * p.1)) * util M.γ x|
        = exp (-(M.ρ * p.1)) * |util M.γ (x + h * w) - util M.γ x| := by
          rw [← mul_sub, abs_mul, abs_of_pos hexp0]
      _ ≤ 1 * ((cl / 2) ^ (-M.γ) * |h * w|) :=
          mul_le_mul hexp hdiff (abs_nonneg _) zero_le_one
      _ ≤ |h| * (exp (M.rhat * τ) / τ) * (cl / 2) ^ (-M.γ) := by
          rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hm hK0
  · rw [M.pertGain_of_notMem t τ h hc hp, abs_zero]; exact hB

end Model

end MFG.Household
