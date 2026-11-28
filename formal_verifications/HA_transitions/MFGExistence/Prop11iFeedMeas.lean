import MFGExistence.Prop11iCont
import MFGExistence.Step3

/-!
# Proposition 11 (i): measurability of the consumption function

The consumption function `c_j(a, t) = (∂ₐ v_j(a, t))^{-1/γ}` is jointly measurable in `(a, t)` on
its domain `a > a̲`, `t ∈ [0, T)`. The value function is continuous on `[a̲, ∞) × [0, T]`
(Lemma 25, `step4`); clamping wealth at `a̲` and dates to `[0, T]` extends it to a jointly
continuous function `vExt` on `ℝ²`, whose derivative in wealth is jointly measurable
(`measurable_deriv_with_param`) and equals `∂ₐ v_j(a, t)` for `a > a̲`.

* `measurable_wealth_joint`: wealth (2) is jointly measurable in the date and the path;
* `cfunM j a τ`: the consumption function on its domain, `0` elsewhere; `measurable_cfunM`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-- Wealth (2) of the household problem from date `t` is jointly measurable in the date and
the path. -/
lemma measurable_wealth_joint (t a : ℝ) (j : Bool) {c : ℝ → Path → ℝ}
    (hc : Measurable (Function.uncurry c)) :
    Measurable fun p : ℝ × Path => wealth M.y (M.Dt t) a j c p.1 p.2 := by
  have hf : Measurable (Function.uncurry fun (τ : ℝ) (ω : Path) =>
      exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω)) :=
    ((M.continuous_Dt t).measurable.comp measurable_fst).neg.exp.mul
      (((measurable_from_top (f := M.y)).comp (measurable_state j)).sub hc)
  have hI := measurable_intervalIntegral_param hf
  exact ((M.continuous_Dt t).measurable.comp measurable_fst).exp.mul (measurable_const.add hI)

/-- The value function extended continuously to `ℝ²`: wealth clamped at the limit and dates
clamped to `[0, T]`. -/
noncomputable def vExt (j : Bool) (τ x : ℝ) : ℝ :=
  (M.v j (max x M.abar) (max 0 (min τ M.T))).toReal

lemma continuous_vExt (j : Bool) : Continuous (Function.uncurry (M.vExt j)) := by
  have h4 : ContinuousOn (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal)
      {p | M.abar ≤ p.1 ∧ p.2 ∈ Icc 0 M.T} := M.step4 M.step3 j
  have hg : Continuous fun q : ℝ × ℝ => (max q.2 M.abar, max 0 (min q.1 M.T)) := by fun_prop
  have hc := h4.comp_continuous hg fun q =>
    ⟨le_max_right _ _, le_max_left _ _, max_le M.hT.le (min_le_right _ _)⟩
  have e : Function.uncurry (M.vExt j) =
      (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) ∘
        (fun q : ℝ × ℝ => (max q.2 M.abar, max 0 (min q.1 M.T))) := by
    funext q; rfl
  rw [e]; exact hc

lemma vExt_eq (j : Bool) {τ x : ℝ} (hτ : τ ∈ Icc 0 M.T) (hx : M.abar ≤ x) :
    M.vExt j τ x = (M.v j x τ).toReal := by
  unfold vExt
  rw [max_eq_left hx, min_eq_left hτ.2, max_eq_right hτ.1]

/-- For `a > a̲` the derivative of the extension in wealth is the marginal value `∂ₐ v_j(a, τ)`. -/
lemma deriv_vExt (j : Bool) {τ x : ℝ} (hτ : τ ∈ Icc 0 M.T) (hx : M.abar < x) :
    deriv (M.vExt j τ) x = M.vderiv j x τ := by
  unfold vderiv
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact M.vExt_eq j hτ (le_of_lt hy)

lemma measurable_deriv_vExt (j : Bool) :
    Measurable fun p : ℝ × ℝ => deriv (M.vExt j p.1) p.2 :=
  measurable_deriv_with_param (M.continuous_vExt j)

/-- **The consumption function on its domain** (`a > a̲`, `t ∈ [0, T)`), and `0` elsewhere. -/
noncomputable def cfunM (j : Bool) (a τ : ℝ) : ℝ :=
  if M.abar < a ∧ τ ∈ Ico 0 M.T then M.cfun j a τ else 0

lemma cfunM_eq (j : Bool) {a τ : ℝ} (ha : M.abar < a) (hτ : τ ∈ Ico 0 M.T) :
    M.cfunM j a τ = M.cfun j a τ := by
  unfold cfunM; rw [ite_eq_left ⟨ha, hτ⟩]

/-- **The consumption function is jointly measurable.** -/
lemma measurable_cfunM (j : Bool) : Measurable fun p : ℝ × ℝ => M.cfunM j p.1 p.2 := by
  have hD : MeasurableSet {p : ℝ × ℝ | M.abar < p.1 ∧ p.2 ∈ Ico 0 M.T} :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurable_snd measurableSet_Ico)
  have hm : Measurable fun p : ℝ × ℝ => (deriv (M.vExt j p.2) p.1) ^ (-1 / M.γ) :=
    ((M.measurable_deriv_vExt j).comp measurable_swap).pow_const _
  have e : (fun p : ℝ × ℝ => M.cfunM j p.1 p.2) =
      {p : ℝ × ℝ | M.abar < p.1 ∧ p.2 ∈ Ico 0 M.T}.piecewise
        (fun p => (deriv (M.vExt j p.2) p.1) ^ (-1 / M.γ)) 0 := by
    funext p
    by_cases h : M.abar < p.1 ∧ p.2 ∈ Ico 0 M.T
    · rw [piecewise_eq_of_mem _ _ _ h, M.cfunM_eq j h.1 h.2, cfun,
        M.deriv_vExt j ⟨h.2.1, h.2.2.le⟩ h.1]
    · rw [piecewise_eq_of_notMem _ _ _ h]
      unfold cfunM; rw [ite_eq_right h]; rfl
  rw [e]
  exact hm.piecewise hD measurable_const

end Model

end MFG.Household
