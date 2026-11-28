import MFGExistence.FiniteValue
import MFGExistence.Comparison

/-!
# Lemma 25 (the value function is a constrained viscosity solution) and Proposition 11(ii)

`Model.lemma25` collects Lemma 25 for the household problem of `Household.lean`: the value
function is finite and continuous on `[a̲, ∞) × [0, T]`, grows less than linearly in wealth,
satisfies `v(·, T) = v∞`, and at date zero prices it is a constrained viscosity solution of (17)
in the sense of Definition 22 that belongs to the growth class `𝒢`.
`Model.proposition11_ii` then gives Proposition 11(ii) from Corollary 24.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-- At the terminal date the objective of every plan is the terminal value. -/
lemma obj_terminal (j : Bool) (a : ℝ) (c : ℝ → Path → ℝ) :
    M.obj M.T a j c = (((M.vinf j a).toReal : ℝ) : EReal) := by
  classical
  have hmeas : M.meas j (M.T - M.T) = 0 := by
    rw [sub_self, meas, Icc_self, Measure.restrict_eq_zero.mpr (by simp), Measure.zero_prod]
  have hterm : M.term M.T a j c =ᵐ[M.P j] fun _ => (M.vinf j a).toReal := by
    filter_upwards [M.ae_hold_pos j] with ω hω
    unfold term
    rw [sub_self, state_of_lt (hω 0)]
    congr 2
    unfold wealth Dt
    simp
  have hint : Integrable (M.term M.T a j c) (M.P j) := (integrable_const _).congr hterm.symm
  unfold obj
  rw [ite_eq_left ⟨fun _ => by rw [hmeas]; simp, by rw [hmeas]; exact integrable_zero_measure, hint⟩,
    hmeas, integral_zero_measure, integral_congr_ae hterm, integral_const, sub_self]
  simp

/-- **The terminal condition** `v(·, T) = v∞`. -/
theorem v_terminal (j : Bool) {a : ℝ} (ha : M.abar ≤ a) :
    M.v j a M.T = (((M.vinf j a).toReal : ℝ) : EReal) := by
  apply le_antisymm
  · exact iSup₂_le fun c _ => (M.obj_terminal j a c).le
  · refine le_iSup₂_of_le (constPlan 0) ⟨isPlan_const le_rfl, ?_⟩ (M.obj_terminal j a _).ge
    refine ae_of_all _ fun ω => ⟨intervalIntegrable_const, fun σ hσ => ?_⟩
    rw [sub_self] at hσ
    have hσ0 : σ = 0 := le_antisymm hσ.2 hσ.1
    subst hσ0
    unfold wealth Dt
    simpa using ha

/-- The terminal condition at date zero prices. -/
theorem W_terminal (j : Bool) {x : ℝ} (hx : (x, M.T) ∈ M.setup.Q) :
    M.W j (x, M.T) = (M.vinf j (exp (M.R M.T) * x)).toReal := by
  rw [W_eq, M.v_terminal j (M.abar_le_of_mem_Q (p := (x, M.T)) hx), EReal.toReal_coe]

/-- Growth at date zero prices from growth in current units. -/
theorem growth_W (h1 : M.Step1) : M.setup.Growth M.W := by
  obtain ⟨-, C, ϑ, hC, hϑ0, hϑ1, hb⟩ := h1
  obtain ⟨eT, heTdef⟩ : ∃ e, e = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have heT : 1 ≤ eT := by rw [heTdef]; exact one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  refine ⟨C * eT ^ ϑ, ϑ, by positivity, hϑ0, hϑ1, fun j p hp => ?_⟩
  obtain ⟨x, t⟩ := p
  have ht := (M.mem_Q.mp hp).1
  have ha := M.abar_le_of_mem_Q (p := (x, t)) hp
  have hW := hb j (exp (M.R t) * x) t ha ht
  rw [← W_eq] at hW
  refine le_trans hW ?_
  -- `e^{R(t)} x - a̲ = e^{R(t)} (x - g(t)) ≤ e^{r̂ T} (x + ν)`
  have hxν := M.setup.x_add_ν_nonneg hp
  simp only at hxν
  have hgν := M.neg_nu_le_g ht
  have hRle : exp (M.R t) ≤ eT := by
    rw [heTdef]; refine exp_le_exp.mpr ?_
    have := M.R_lip t 0
    rw [M.R_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at this
    have := le_abs_self (M.R t)
    have := mul_le_mul_of_nonneg_left ht.2 M.rhat_nonneg
    linarith
  have hdiff : exp (M.R t) * x - M.abar = exp (M.R t) * (x - exp (-M.R t) * M.abar) := by
    rw [mul_sub, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have h0 : 0 ≤ x - exp (-M.R t) * M.abar := by have := (M.mem_Q.mp hp).2; simp only at this; linarith
  have hle : exp (M.R t) * x - M.abar ≤ eT * (x + M.setup.ν) := by
    rw [hdiff]
    exact mul_le_mul hRle (by linarith) h0 (by linarith)
  have hpow : (exp (M.R t) * x - M.abar) ^ ϑ ≤ eT ^ ϑ * (x + M.setup.ν) ^ ϑ := by
    rw [← mul_rpow (by linarith) hxν]
    exact rpow_le_rpow (by rw [hdiff]; exact mul_nonneg (exp_pos _).le h0) hle hϑ0
  have h1' : 1 ≤ eT ^ ϑ := one_le_rpow heT hϑ0
  have hp0 : 0 ≤ (x + M.setup.ν) ^ ϑ := rpow_nonneg hxν _
  calc C * (1 + (exp (M.R t) * x - M.abar) ^ ϑ) ≤ C * (1 + eT ^ ϑ * (x + M.setup.ν) ^ ϑ) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ ≤ C * eT ^ ϑ * (1 + (x + M.setup.ν) ^ ϑ) := by nlinarith

/-- Lemma 25 from Steps 1 to 4 of its proof. -/
theorem lemma25_of_steps (h1 : M.Step1) (h2 : M.Step2) (h3 : M.Step3) (h4 : M.Step4) :
    (∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T → M.v j a t ≠ ⊥ ∧ M.v j a t ≠ ⊤) ∧
    (∀ j, ContinuousOn (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal)
      {p | M.abar ≤ p.1 ∧ p.2 ∈ Icc 0 M.T}) ∧
    (∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T →
      |(M.v j a t).toReal| ≤ C * (1 + (a - M.abar) ^ ϑ)) ∧
    (∀ j a, M.abar ≤ a → M.v j a M.T = (((M.vinf j a).toReal : ℝ) : EReal)) ∧
    M.setup.IsSub M.W ∧ M.setup.IsSuper M.W ∧ M.setup.Growth M.W :=
  ⟨h1.1, h4, h1.2, fun j _ ha => M.v_terminal j ha, M.isSub_of_steps h1 h2 h3 h4,
    M.isSuper_of_steps h1 h3 h4, M.growth_W h1⟩

/-- Lemma 25 from Steps 3 and 4 of its proof; Steps 1, 2 and 5 are proved. -/
theorem lemma25_of_step34 (h3 : M.Step3) (h4 : M.Step4) :
    (∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T → M.v j a t ≠ ⊥ ∧ M.v j a t ≠ ⊤) ∧
    (∀ j, ContinuousOn (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal)
      {p | M.abar ≤ p.1 ∧ p.2 ∈ Icc 0 M.T}) ∧
    (∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T →
      |(M.v j a t).toReal| ≤ C * (1 + (a - M.abar) ^ ϑ)) ∧
    (∀ j a, M.abar ≤ a → M.v j a M.T = (((M.vinf j a).toReal : ℝ) : EReal)) ∧
    M.setup.IsSub M.W ∧ M.setup.IsSuper M.W ∧ M.setup.Growth M.W :=
  M.lemma25_of_steps M.step1 M.step2 h3 h4

/-- Proposition 11(ii) from Steps 3 and 4 of the proof of Lemma 25. -/
theorem proposition11_ii_of_step34 (h3 : M.Step3) (h4 : M.Step4)
    {V : Bool → ℝ × ℝ → ℝ} (hV : M.setup.IsSub V ∧ M.setup.IsSuper V) (gV : M.setup.Growth V)
    (hT : ∀ j x, (x, M.T) ∈ M.setup.Q → V j (x, M.T) = (M.vinf j (exp (M.R M.T) * x)).toReal) :
    ∀ j, ∀ p ∈ M.setup.Q, V j p = M.W j p := by
  obtain ⟨-, -, -, -, hsub, hsup, hg⟩ := M.lemma25_of_step34 h3 h4
  refine M.setup.uniqueness hV ⟨hsub, hsup⟩ gV hg fun j p hp hpT => ?_
  obtain ⟨x, t⟩ := p
  have ht : t = M.T := hpT
  subst ht
  rw [hT j x hp, M.W_terminal j hp]

end Model

end MFG.Household
