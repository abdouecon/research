import MFGExistence.Step5Paths

/-!
# Deflators and wealth along a path

For a cumulative return `D(σ) = ∫₀^σ r̃` with a bounded measurable rate `r̃`, the deflator satisfies
`e^{-D(σ)} = 1 - ∫₀^σ r̃ e^{-D}` (`exp_neg_integral_eq`). This is the fact behind the observation
that consuming disposable income `y + r̃ a̲` keeps wealth above the limit (`wealth_disp`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- `exp` is Lipschitz on `[-M, M]` with constant `e^M`. -/
lemma lipschitzOn_exp (M : ℝ) : LipschitzOnWith (Real.toNNReal (exp M)) exp (Icc (-M) M) := by
  refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => differentiableAt_exp) fun x hx => ?_
  rw [Real.deriv_exp, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    Real.coe_toNNReal _ (exp_pos _).le]
  exact exp_le_exp.mpr hx.2

lemma intervalIntegrable_of_bdd {rr : ℝ → ℝ} {B : ℝ} (hm : Measurable rr)
    (hb : ∀ s, |rr s| ≤ B) (a b : ℝ) : IntervalIntegrable rr volume a b := by
  refine (intervalIntegrable_const (c := B)).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb s)
  simp only [Real.norm_eq_abs]; rw [abs_of_nonneg hB]; exact hb s

/-- **The deflator.** `e^{-D(σ)} = 1 - ∫₀^σ r̃ e^{-D}` for `D(σ) = ∫₀^σ r̃`. -/
theorem exp_neg_integral_eq {rr : ℝ → ℝ} {B : ℝ} (hm : Measurable rr) (hb : ∀ s, |rr s| ≤ B)
    (σ : ℝ) : exp (-∫ s in (0:ℝ)..σ, rr s) =
      1 - ∫ τ in (0:ℝ)..σ, rr τ * exp (-∫ s in (0:ℝ)..τ, rr s) := by
  have hII := intervalIntegrable_of_bdd hm hb
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb 0)
  set D : ℝ → ℝ := fun x => ∫ s in (0:ℝ)..x, rr s with hDdef
  have hDac : AbsolutelyContinuousOnInterval (fun x => -D x) 0 σ :=
    ((hII 0 σ).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc).neg
  have hrange : MapsTo (fun x => -D x) (uIcc 0 σ) (Icc (-(B * |σ|)) (B * |σ|)) := by
    intro x hx
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := rr)
      (C := B) (fun s _ => by simpa [Real.norm_eq_abs] using hb s)
    simp only [Real.norm_eq_abs, sub_zero] at h1
    have hx' : |x| ≤ |σ| := by
      rcases le_total 0 σ with h | h
      · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
      · rw [uIcc_of_ge h] at hx; rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]
    have h2 : B * |x| ≤ B * |σ| := mul_le_mul_of_nonneg_left hx' hB
    have h3 := abs_le.mp (le_trans h1 h2)
    exact ⟨by simp only [hDdef]; linarith [h3.2], by simp only [hDdef]; linarith [h3.1]⟩
  have hfac : AbsolutelyContinuousOnInterval (exp ∘ fun x => -D x) 0 σ :=
    (lipschitzOn_exp (B * |σ|)).comp_absolutelyContinuousOnInterval hrange hDac
  have hftc := hfac.integral_deriv_eq_sub
  have hderiv : ∀ᵐ τ, τ ∈ uIcc 0 σ →
      deriv (exp ∘ fun x => -D x) τ = -(rr τ * exp (-D τ)) := by
    filter_upwards [(hII 0 σ).ae_hasDerivAt_integral] with τ hτ hτmem
    have hD : HasDerivAt D (rr τ) τ := hτ hτmem 0 left_mem_uIcc
    have hd : HasDerivAt (fun x => exp (-D x)) (exp (-D τ) * -(rr τ)) τ := hD.neg.exp
    rw [show (exp ∘ fun x => -D x) = fun x => exp (-D x) from rfl, hd.deriv]
    ring
  have hint : ∫ τ in (0:ℝ)..σ, deriv (exp ∘ fun x => -D x) τ =
      ∫ τ in (0:ℝ)..σ, -(rr τ * exp (-D τ)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hderiv] with τ hτ hτI
    exact hτ (uIoc_subset_uIcc hτI)
  rw [hint, intervalIntegral.integral_neg] at hftc
  simp only [Function.comp, hDdef, intervalIntegral.integral_same, neg_zero, exp_zero] at hftc
  linarith

namespace Model

variable (M : Model)

/-- The cumulative return from date `t` is the integral of the shifted rate. -/
lemma Dt_eq_integral (t σ : ℝ) : M.Dt t σ = ∫ s in (0:ℝ)..σ, M.r (t + s) := by
  rw [Dt, M.R_sub, intervalIntegral.integral_comp_add_left (fun s => M.r s) t, add_zero]

lemma abs_r_shift_le (t s : ℝ) : |M.r (t + s)| ≤ M.rhat := M.abs_r_le _

lemma measurable_r_shift (t : ℝ) : Measurable fun s => M.r (t + s) :=
  M.hr_meas.comp (measurable_const.add measurable_id)

end Model

/-- Wealth at prices of the starting date, for any cumulative return with `D(0) = 0`. -/
lemma deflated_wealth_gen (y : Bool → ℝ) (D : ℝ → ℝ) (a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    (σ : ℝ) (ω : Path) :
    exp (-D σ) * wealth y D a j c σ ω =
      a + ∫ τ in (0:ℝ)..σ, exp (-D τ) * (y (state j τ ω) - c τ ω) := by
  unfold wealth
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- The plan that consumes disposable income `y + r̃ a̲`. It keeps wealth above the limit:
`a(σ) = a̲ + (a - a̲) e^{D(σ)}`. -/
noncomputable def dispPlan (y : Bool → ℝ) (rr : ℝ → ℝ) (abar : ℝ) (j : Bool) :
    ℝ → Path → ℝ := fun σ ω => y (state j σ ω) + rr σ * abar

lemma wealth_disp {y : Bool → ℝ} {rr : ℝ → ℝ} {B : ℝ} (hm : Measurable rr)
    (hb : ∀ s, |rr s| ≤ B) (abar a : ℝ) (j : Bool) (σ : ℝ) (ω : Path) :
    wealth y (fun σ => ∫ s in (0:ℝ)..σ, rr s) a j (dispPlan y rr abar j) σ ω =
      abar + (a - abar) * exp (∫ s in (0:ℝ)..σ, rr s) := by
  have h := deflated_wealth_gen y (fun σ => ∫ s in (0:ℝ)..σ, rr s) a j (dispPlan y rr abar j) σ ω
  have hint : ∫ τ in (0:ℝ)..σ, exp (-∫ s in (0:ℝ)..τ, rr s) *
      (y (state j τ ω) - dispPlan y rr abar j τ ω) =
      -abar * ∫ τ in (0:ℝ)..σ, rr τ * exp (-∫ s in (0:ℝ)..τ, rr s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [dispPlan]; ring
  rw [hint] at h
  have hE := exp_neg_integral_eq hm hb σ
  have hpos := exp_pos (∫ s in (0:ℝ)..σ, rr s)
  have e1 : exp (∫ s in (0:ℝ)..σ, rr s) * exp (-∫ s in (0:ℝ)..σ, rr s) = 1 := by
    rw [← exp_add]; simp
  have : wealth y (fun σ => ∫ s in (0:ℝ)..σ, rr s) a j (dispPlan y rr abar j) σ ω =
      exp (∫ s in (0:ℝ)..σ, rr s) * (a + -abar *
        ∫ τ in (0:ℝ)..σ, rr τ * exp (-∫ s in (0:ℝ)..τ, rr s)) := by
    rw [← h, ← mul_assoc, e1, one_mul]
  rw [this]
  have e2 : ∫ τ in (0:ℝ)..σ, rr τ * exp (-∫ s in (0:ℝ)..τ, rr s) =
      1 - exp (-∫ s in (0:ℝ)..σ, rr s) := by linarith
  rw [e2]
  have e3 : exp (∫ s in (0:ℝ)..σ, rr s) * (a + -abar * (1 - exp (-∫ s in (0:ℝ)..σ, rr s))) =
      exp (∫ s in (0:ℝ)..σ, rr s) * a - abar * exp (∫ s in (0:ℝ)..σ, rr s) +
        abar * (exp (∫ s in (0:ℝ)..σ, rr s) * exp (-∫ s in (0:ℝ)..σ, rr s)) := by ring
  rw [e3, e1]; ring

end MFG.Household
