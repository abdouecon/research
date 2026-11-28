import Mathlib

/-!
# Appendix E: setting, constrained viscosity solutions, helper lemmas

Wealth is measured at date zero prices, `x = e^{-R(t)} a`. The state space is
`𝒬 = {(x,t) : t ∈ [0,T], x ≥ g(t)}` with `g(t) = e^{-R(t)} a̲`, and `𝒬°` is the part above the
limit. Equation (17) is
`ρ w_j - ∂_t w_j = H̃(e^{-R(t)} ∂_x w_j) + e^{-R(t)} y_j ∂_x w_j + λ_j (w_{-j} - w_j)`.

The Hamiltonian `H̃` takes values in `EReal`, because it is `+∞` for a nonpositive marginal
value. The comparison proof uses only that `H̃` is nonincreasing; `Htilde_antitone` proves this
for `H̃(μ) = sup_{c ≥ 0} (u(c) - μ c)` and every utility function `u`.

The cumulative return `R` enters only through `R(0) = 0` and the Lipschitz bound
`|R(t) - R(s)| ≤ r̂ |t - s|`, which holds for `R(t) = ∫₀ᵗ r` whenever `|r| ≤ r̂`, as in Appendix E,
where `r̂` bounds the rate before and after `T`.
-/

namespace MFG.Comparison

open Set Real

/-- The data of Appendix E. Income states are indexed by `Bool`, and `!j` is the other state. -/
structure Setup where
  T : ℝ
  ρ : ℝ
  rhat : ℝ
  ybar : ℝ
  abar : ℝ
  R : ℝ → ℝ
  y : Bool → ℝ
  lam : Bool → ℝ
  Ht : ℝ → EReal
  hT : 0 < T
  hρ : 0 < ρ
  hrhat : 0 ≤ rhat
  habar : abar ≤ 0
  hR0 : R 0 = 0
  hRlip : ∀ t s, |R t - R s| ≤ rhat * |t - s|
  hy0 : ∀ j, 0 ≤ y j
  hyb : ∀ j, y j ≤ ybar
  hlam : ∀ j, 0 ≤ lam j
  hHt : Antitone Ht

variable (S : Setup)

/-- The borrowing limit at date zero prices, `g(t) = e^{-R(t)} a̲`. -/
noncomputable def Setup.g (t : ℝ) : ℝ := exp (-S.R t) * S.abar
/-- `ν = e^{r̂ T} |a̲|`. -/
noncomputable def Setup.ν : ℝ := exp (S.rhat * S.T) * (-S.abar)
/-- `Γ = 1 + y₂ e^{r̂ T}`. -/
noncomputable def Setup.Γ : ℝ := 1 + S.ybar * exp (S.rhat * S.T)
/-- `ψ(x) = 1 + ν + x`. -/
noncomputable def Setup.ψ (x : ℝ) : ℝ := 1 + S.ν + x
/-- The state space `𝒬`. -/
def Setup.Q : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 S.T ∧ S.g p.2 ≤ p.1}
/-- The states above the limit, `𝒬°`. -/
def Setup.Qint : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 S.T ∧ S.g p.2 < p.1}

/-- Partial derivatives of a test function. -/
noncomputable def dx (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ φ p (1, 0)
noncomputable def dt (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ φ p (0, 1)

/-- The left side of (17) without the Hamiltonian, at a point and for a test function. -/
noncomputable def Setup.lhs (V : Bool → ℝ × ℝ → ℝ) (j : Bool) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -dt φ p + S.ρ * V j p - S.y j * (exp (-S.R p.2) * dx φ p) - S.lam j * (V (!j) p - V j p)

/-- **Definition 22, subsolution.** Continuous on `𝒬`, and for every continuously
differentiable test function touching from above relative to `𝒬` at a point of `𝒬` before `T`,
the left side is at most `H̃`. -/
def Setup.IsSub (U : Bool → ℝ × ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (U j) S.Q) ∧
  ∀ j (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ), ContDiff ℝ 1 φ → p ∈ S.Q → p.2 < S.T →
    IsLocalMaxOn (fun q => U j q - φ q) S.Q p →
    ((S.lhs U j φ p : ℝ) : EReal) ≤ S.Ht (exp (-S.R p.2) * dx φ p)

/-- **Definition 22, supersolution.** Continuous on `𝒬`, and for every continuously
differentiable test function touching from below relative to `𝒬` at a point of `𝒬°` before
`T`, the left side is at least `H̃`. -/
def Setup.IsSuper (W : Bool → ℝ × ℝ → ℝ) : Prop :=
  (∀ j, ContinuousOn (W j) S.Q) ∧
  ∀ j (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ), ContDiff ℝ 1 φ → p ∈ S.Qint → p.2 < S.T →
    IsLocalMinOn (fun q => W j q - φ q) S.Q p →
    S.Ht (exp (-S.R p.2) * dx φ p) ≤ ((S.lhs W j φ p : ℝ) : EReal)

/-- The growth class `𝒢`: `|W_j(x,t)| ≤ C (1 + (x+ν)^ϑ)` on `𝒬` with `0 ≤ ϑ < 1`. -/
def Setup.Growth (V : Bool → ℝ × ℝ → ℝ) : Prop :=
  ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ j, ∀ p ∈ S.Q, |V j p| ≤ C * (1 + (p.1 + S.ν) ^ ϑ)

/-! ## The Hamiltonian -/

/-- `H̃(μ) = sup_{c ≥ 0} (u(c) - μ c)`, with `u` valued in `EReal` so that `log 0 = -∞` is allowed. -/
noncomputable def Htilde (u : ℝ → EReal) (μ : ℝ) : EReal :=
  ⨆ c ∈ Ici (0:ℝ), u c - ((μ * c : ℝ) : EReal)

/-- `H̃` is nonincreasing, for every utility function. -/
theorem Htilde_antitone (u : ℝ → EReal) : Antitone (Htilde u) := by
  intro μ μ' h
  unfold Htilde
  refine iSup₂_mono fun c hc => ?_
  have : ((μ * c : ℝ) : EReal) ≤ ((μ' * c : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right h hc)
  exact EReal.sub_le_sub (le_refl _) this

/-! ## Helper lemmas -/

lemma Setup.exp_negR_le {t : ℝ} (ht : t ∈ Icc 0 S.T) : exp (-S.R t) ≤ exp (S.rhat * S.T) := by
  apply exp_le_exp.mpr
  have h := S.hRlip t 0
  rw [S.hR0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
  have : S.rhat * t ≤ S.rhat * S.T := mul_le_mul_of_nonneg_left ht.2 S.hrhat
  have := neg_abs_le (S.R t)
  linarith

lemma Setup.exp_negR_ge {t : ℝ} (ht : t ∈ Icc 0 S.T) : exp (-(S.rhat * S.T)) ≤ exp (-S.R t) := by
  apply exp_le_exp.mpr
  have h := S.hRlip t 0
  rw [S.hR0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h
  have : S.rhat * t ≤ S.rhat * S.T := mul_le_mul_of_nonneg_left ht.2 S.hrhat
  have := le_abs_self (S.R t)
  linarith

/-- `|e^a - e^b| ≤ e^{max(a,b)} |a - b|`. -/
lemma abs_exp_sub_exp_le (a b : ℝ) : |exp a - exp b| ≤ exp (max a b) * |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith [exp_le_exp.mpr h]), abs_of_nonpos (by linarith)]
    have := add_one_le_exp (a - b)
    have e : exp a = exp b * exp (a - b) := by rw [← exp_add]; ring_nf
    rw [e]; nlinarith [exp_pos b]
  · rw [max_eq_left h, abs_of_nonneg (by linarith [exp_le_exp.mpr h]), abs_of_nonneg (by linarith)]
    have := add_one_le_exp (b - a)
    have e : exp b = exp a * exp (b - a) := by rw [← exp_add]; ring_nf
    rw [e]; nlinarith [exp_pos a]

/-- `t ↦ e^{-R(t)}` is Lipschitz on `[0,T]` with constant `r̂ e^{r̂ T}`. -/
lemma Setup.exp_negR_lip {t s : ℝ} (ht : t ∈ Icc 0 S.T) (hs : s ∈ Icc 0 S.T) :
    |exp (-S.R t) - exp (-S.R s)| ≤ S.rhat * exp (S.rhat * S.T) * |t - s| := by
  refine le_trans (abs_exp_sub_exp_le _ _) ?_
  have h1 : exp (max (-S.R t) (-S.R s)) ≤ exp (S.rhat * S.T) := by
    rcases le_total (-S.R t) (-S.R s) with h | h
    · rw [max_eq_right h]; exact S.exp_negR_le hs
    · rw [max_eq_left h]; exact S.exp_negR_le ht
  have h2 : |-S.R t - -S.R s| ≤ S.rhat * |t - s| := by
    rw [show -S.R t - -S.R s = -(S.R t - S.R s) by ring, abs_neg]; exact S.hRlip t s
  calc exp (max (-S.R t) (-S.R s)) * |-S.R t - -S.R s|
      ≤ exp (S.rhat * S.T) * (S.rhat * |t - s|) :=
        mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le
    _ = S.rhat * exp (S.rhat * S.T) * |t - s| := by ring

lemma Setup.g_lip {t s : ℝ} (ht : t ∈ Icc 0 S.T) (hs : s ∈ Icc 0 S.T) :
    |S.g t - S.g s| ≤ S.ν * S.rhat * |t - s| := by
  unfold Setup.g Setup.ν
  rw [← sub_mul, abs_mul, abs_of_nonpos S.habar]
  have := S.exp_negR_lip ht hs
  have hA : 0 ≤ -S.abar := by linarith [S.habar]
  calc |exp (-S.R t) - exp (-S.R s)| * -S.abar
      ≤ S.rhat * exp (S.rhat * S.T) * |t - s| * -S.abar := mul_le_mul_of_nonneg_right this hA
    _ = exp (S.rhat * S.T) * -S.abar * S.rhat * |t - s| := by ring

lemma Setup.ν_nonneg : 0 ≤ S.ν := mul_nonneg (exp_pos _).le (by linarith [S.habar])

/-- On `𝒬`, `x + ν ≥ 0`. -/
lemma Setup.x_add_ν_nonneg {p : ℝ × ℝ} (hp : p ∈ S.Q) : 0 ≤ p.1 + S.ν := by
  have h1 := S.exp_negR_le hp.1
  have : S.g p.2 ≥ -S.ν := by
    unfold Setup.g Setup.ν
    have hA : 0 ≤ -S.abar := by linarith [S.habar]
    nlinarith [mul_le_mul_of_nonneg_right h1 hA]
  linarith [hp.2]

lemma Setup.Γ_pos : 0 < S.Γ := by
  unfold Setup.Γ
  have := mul_nonneg (le_trans (S.hy0 true) (S.hyb true)) (exp_pos (S.rhat * S.T)).le
  linarith

lemma Setup.continuous_g : Continuous S.g := by
  have hR : Continuous S.R := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε / (S.rhat + 1), div_pos hε (by linarith [S.hrhat]), fun s hs => ?_⟩
    rw [Real.dist_eq] at hs ⊢
    calc |S.R s - S.R t| ≤ S.rhat * |s - t| := S.hRlip s t
      _ ≤ S.rhat * (ε / (S.rhat + 1)) := mul_le_mul_of_nonneg_left hs.le S.hrhat
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith [S.hrhat])]
        nlinarith [S.hrhat]
  unfold Setup.g; fun_prop

lemma Setup.isClosed_Q : IsClosed S.Q := by
  have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc 0 S.T} := isClosed_Icc.preimage continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | S.g p.2 ≤ p.1} :=
    isClosed_le (S.continuous_g.comp continuous_snd) continuous_fst
  exact h1.inter h2

/-- The part of `𝒬` with wealth at most `X` is compact. -/
lemma Setup.isCompact_Q_le (X : ℝ) : IsCompact (S.Q ∩ {p | p.1 ≤ X}) := by
  refine (isCompact_Icc (a := ((-S.ν, 0) : ℝ × ℝ)) (b := (X, S.T))).of_isClosed_subset
    (S.isClosed_Q.inter (isClosed_le continuous_fst continuous_const)) ?_
  intro p hp
  have := S.x_add_ν_nonneg hp.1
  exact ⟨⟨by show -S.ν ≤ p.1; linarith, hp.1.1.1⟩, ⟨hp.2, hp.1.1.2⟩⟩

/-- Partial derivative in wealth as an ordinary derivative. -/
lemma dx_eq {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (h : HasDerivAt (fun x => φ (x, p.2)) d p.1) : dx φ p = d := by
  have h2 := (hφ.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).hasDerivAt
  have := h2.unique h
  simpa [dx] using this

/-- Partial derivative in time as an ordinary derivative. -/
lemma dt_eq {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ} (hφ : DifferentiableAt ℝ φ p)
    (h : HasDerivAt (fun t => φ (p.1, t)) d p.2) : dt φ p = d := by
  have h2 := (hφ.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt
  have := h2.unique h
  simpa [dt] using this

/-- Sublinear powers are dominated by any linear function plus a constant. -/
lemma rpow_le_linear {ϑ η : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (hη : 0 < η) :
    ∃ K, ∀ y : ℝ, 0 ≤ y → y ^ ϑ ≤ η * y + K := by
  set y0 := η ^ (1 / (ϑ - 1)) with hy0
  have hy0pos : 0 < y0 := rpow_pos_of_pos hη _
  refine ⟨y0 ^ ϑ, fun y hy => ?_⟩
  rcases le_total y y0 with h | h
  · have := rpow_le_rpow hy h hϑ0
    nlinarith [mul_nonneg hη.le hy]
  · have hypos : 0 < y := lt_of_lt_of_le hy0pos h
    have e1 : y ^ ϑ = y ^ (ϑ - 1) * y := by
      rw [rpow_sub_one hypos.ne', div_mul_cancel₀ _ hypos.ne']
    have e2 : y0 ^ (ϑ - 1) = η := by
      rw [hy0, ← rpow_mul hη.le, div_mul_cancel₀ _ (by linarith : ϑ - 1 ≠ 0), rpow_one]
    have h3 : y ^ (ϑ - 1) ≤ y0 ^ (ϑ - 1) := rpow_le_rpow_of_nonpos hy0pos h (by linarith)
    rw [e1, ← e2]
    nlinarith [rpow_pos_of_pos hy0pos ϑ]

/-- `|x| ≤ K + 1` whenever `x² ≤ K`. -/
lemma abs_le_of_sq_le {x K : ℝ} (h : x ^ 2 ≤ K) : |x| ≤ K + 1 := by
  rcases le_total |x| 1 with h1 | h1
  · nlinarith [sq_nonneg x]
  · have : |x| ≤ |x| ^ 2 := by nlinarith
    rw [sq_abs] at this; linarith

end MFG.Comparison
