import MFGExistence.Household

/-!
# The household problem in the setting of Appendix E

`Model.setup` is the `Comparison.Setup` of Appendix E for a model with a rate path in the band:
`R(t) = ∫₀ᵗ r`, `r̂ = max(|r_lo|, |r_hi|)`, `y₂` bounds income, and `H̃` is the Hamiltonian of the
CRRA utility. `Model.W` is the value function at date zero prices, `w_j(x,t) = v_j(e^{R(t)} x, t)`.

The statements `Model.Step1` to `Model.Step4` are the first four steps of the proof of Lemma 25,
stated for the model of `Household.lean`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Primitives

variable (M : Primitives)

lemma rhat_nonneg : 0 ≤ M.rhat := le_max_of_le_left (abs_nonneg _)

lemma y_nonneg (j : Bool) : 0 ≤ M.y j := by
  cases j
  · exact M.hy1.le
  · linarith [M.hy1, M.hy12]

lemma y_le (j : Bool) : M.y j ≤ M.y true := by
  cases j
  · exact M.hy12.le
  · exact le_rfl

lemma y_pos (j : Bool) : 0 < M.y j := by
  cases j
  · exact M.hy1
  · linarith [M.hy1, M.hy12]

lemma zlo_pos : 0 < M.zlo := by
  unfold zlo; have := M.hceil; linarith

lemma abs_le_rhat {x : ℝ} (h1 : M.rlo ≤ x) (h2 : x ≤ M.rhi) : |x| ≤ M.rhat := by
  unfold rhat
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_max_of_le_right (le_trans h2 (le_abs_self _))
  · rw [abs_of_nonpos hx]
    exact le_max_of_le_left (le_trans (by linarith) (neg_le_abs _))

lemma abs_rinf_le : |M.rinf| ≤ M.rhat := M.abs_le_rhat M.hlo M.hhi

end Primitives

namespace Model

variable (M : Model)

lemma abs_r_le (t : ℝ) : |M.r t| ≤ M.rhat := M.abs_le_rhat (M.hr_lo t) (M.hr_hi t)

lemma intervalIntegrable_r (a b : ℝ) : IntervalIntegrable M.r volume a b := by
  refine (intervalIntegrable_const (c := M.rhat)).mono_fun M.hr_meas.aestronglyMeasurable ?_
  refine ae_of_all _ (fun t => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg M.rhat_nonneg]
  exact M.abs_r_le t

lemma R_sub (t s : ℝ) : M.R t - M.R s = ∫ u in s..t, M.r u := by
  unfold R
  rw [intervalIntegral.integral_interval_sub_left (M.intervalIntegrable_r _ _)
    (M.intervalIntegrable_r _ _)]

lemma R_lip (t s : ℝ) : |M.R t - M.R s| ≤ M.rhat * |t - s| := by
  rw [M.R_sub]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (f := M.r)
    (C := M.rhat) (fun u _ => by simpa [Real.norm_eq_abs] using M.abs_r_le u)
  simpa [Real.norm_eq_abs] using this

lemma R_zero : M.R 0 = 0 := by simp [R]

/-- The setting of Appendix E for the model. -/
noncomputable def setup : Comparison.Setup where
  T := M.T
  ρ := M.ρ
  rhat := M.rhat
  ybar := M.y true
  abar := M.abar
  R := M.R
  y := M.y
  lam := M.lam
  Ht := Comparison.Htilde (utilE M.γ)
  hT := M.hT
  hρ := M.hρ
  hrhat := M.rhat_nonneg
  habar := M.habar
  hR0 := M.R_zero
  hRlip := M.R_lip
  hy0 := M.y_nonneg
  hyb := M.y_le
  hlam := fun j => (M.hlam j).le
  hHt := Comparison.Htilde_antitone _

/-! ## The steps of the proof of Lemma 25 -/

/-- **Step 1 of the proof of Lemma 25 (growth).** The value is finite on `[a̲, ∞) × [0, T]` and
grows less than linearly in wealth. -/
def Step1 : Prop :=
  (∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T → M.v j a t ≠ ⊥ ∧ M.v j a t ≠ ⊤) ∧
  ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T →
    |(M.v j a t).toReal| ≤ C * (1 + (a - M.abar) ^ ϑ)

/-- **Step 2 of the proof of Lemma 25 (continuity in wealth).** The value is nondecreasing in
wealth and continuous in wealth uniformly in time; the reflection argument gives a Lipschitz
bound. -/
def Step2 : Prop :=
  (∀ j a a' t, M.abar ≤ a → a ≤ a' → t ∈ Icc 0 M.T → M.v j a t ≤ M.v j a' t) ∧
  ∃ L : ℝ, 0 ≤ L ∧ ∀ j a a' t, M.abar ≤ a → a ≤ a' → t ∈ Icc 0 M.T →
    (M.v j a' t).toReal - (M.v j a t).toReal ≤ L * (a' - a)

/-- The value at `t + h` along a path, the integrand of the right side of (18). -/
noncomputable def contVal (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) : ℝ :=
  (M.v (state j h ω) (wealth M.y (M.Dt t) a j c h ω) (t + h)).toReal

/-- The right side of the dynamic programming principle (18): utility on `[t, t+h]` and the
discounted value at `t + h`. -/
noncomputable def dppRhs (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) : ℝ :=
  (∫ p, M.run c p ∂(M.meas j h)) + exp (-(M.ρ * h)) * ∫ ω, M.contVal j a t h c ω ∂(M.P j)

/-- **Step 3 of the proof of Lemma 25 (dynamic programming).** First, the inequality (18) for
every plan that keeps wealth above the limit on `[t, t+h]`. Second, (18) with the reverse
inequality for every feasible plan with a finite objective; for the optimal plan this gives the
equality of the paper. In both cases the right side of (18) is well defined: the value at
`t + h` is integrable. -/
def Step3 : Prop :=
  (∀ (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ), t ∈ Icc 0 M.T → 0 ≤ h → t + h ≤ M.T →
    M.abar ≤ a → IsPlan c → M.FeasibleOn t h a j c → M.PosCons (M.meas j h) c →
    Integrable (M.run c) (M.meas j h) →
    Integrable (M.contVal j a t h c) (M.P j) ∧ ((M.dppRhs j a t h c : ℝ) : EReal) ≤ M.v j a t) ∧
  (∀ (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ), t ∈ Icc 0 M.T → 0 ≤ h → t + h ≤ M.T →
    IsPlan c → M.Feasible t a j c → M.obj t a j c ≠ ⊥ →
    Integrable (M.contVal j a t h c) (M.P j) ∧ (M.obj t a j c).toReal ≤ M.dppRhs j a t h c)

/-- **Steps 2 and 4 of the proof of Lemma 25 (continuity).** The value is continuous on
`[a̲, ∞) × [0, T]`. -/
def Step4 : Prop :=
  ∀ j, ContinuousOn (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal) {p | M.abar ≤ p.1 ∧ p.2 ∈ Icc 0 M.T}

end Model

end MFG.Household
