import MFGExistence.Concavity
import MFGExistence.DPPLower

/-!
# The population of households and the infinite horizon problem

As in Section 2, households are indexed by their initial state `x = (a₀, j₀)`, distributed
according to a law `ν`, and their income path. The sample space is `IState × Path` with the law
`popP ν = ν ⊗ P_{j₀}`. A population plan (`IsPPlan`) is a nonnegative jointly measurable process
whose value at a date depends only on the initial state and on the income path up to that date;
for each initial state `x` its section `sec c x` is a plan of the household that starts at `x`.

For Lemmas 19 and 20 it is convenient to also work with the problem on `[0, ∞)` without terminal
value, under the rate path `r`, which equals `r∞` after `T` (`JI`, `VI`). This file proves the
budget bounds of this problem (`budgetI`, `integral_expRho_le`) and its two bounds:
the payoff of every plan is bounded above (`JI_le`), and the plan that consumes disposable income
is feasible with a finite payoff (`pdisp`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-- Initial states of households: wealth and income state. -/
abbrev IState := ℝ × Bool

namespace Model

variable (M : Model)

/-! ## Households -/

/-- The law of the holding times of a household with initial state `x`. -/
noncomputable def initKer : Kernel IState Path where
  toFun x := M.P x.2
  measurable' := (measurable_of_countable M.P).comp measurable_snd

lemma initKer_apply (x : IState) : M.initKer x = M.P x.2 := rfl

instance : IsMarkovKernel M.initKer :=
  ⟨fun x => by rw [initKer_apply]; infer_instance⟩

/-- The law of households: initial state and holding times. -/
noncomputable def popP (ν : Measure IState) : Measure (IState × Path) := ν ⊗ₘ M.initKer

instance (ν : Measure IState) [IsProbabilityMeasure ν] : IsProbabilityMeasure (M.popP ν) := by
  unfold popP; infer_instance

/-- A plan of the population: nonnegative, jointly measurable, and, on the canonical space of
income paths, its value at a date depends only on the initial state and on the path up to
that date. -/
structure IsPPlan (c : ℝ → IState × Path → ℝ) : Prop where
  meas : Measurable (Function.uncurry c)
  nonneg : ∀ σ p, 0 ≤ c σ p
  adapted : ∀ σ, 0 ≤ σ → ∀ x ω ω', Nice ω → Nice ω' → SameHist σ ω ω' →
    c σ (x, ω) = c σ (x, ω')

/-- The plan of the household with initial state `x`. -/
def sec (c : ℝ → IState × Path → ℝ) (x : IState) : ℝ → Path → ℝ := fun σ ω => c σ (x, ω)

lemma IsPPlan.isPlan_sec {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (x : IState) :
    IsPlan (sec c x) :=
  ⟨hc.meas.comp ((measurable_fst).prodMk (measurable_const.prodMk measurable_snd)),
    fun σ ω => hc.nonneg σ (x, ω), fun σ hσ ω ω' hn hn' hs => hc.adapted σ hσ x ω ω' hn hn' hs⟩

/-- Wealth (2) of household `p = (x, ω)` at date `σ`. -/
noncomputable def pw (c : ℝ → IState × Path → ℝ) (σ : ℝ) (p : IState × Path) : ℝ :=
  wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec c p.1) σ p.2

/-- Feasibility on `[0, ∞)`: consumption is locally integrable and wealth stays above the limit,
almost surely. -/
def PFeasI (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : Prop :=
  ∀ᵐ p ∂(M.popP ν), ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ ∧
    M.abar ≤ M.pw c σ p

/-- Dates in `[0, ∞)` and households. -/
noncomputable def pmeasI (ν : Measure IState) : Measure (ℝ × (IState × Path)) :=
  (volume.restrict (Ici (0:ℝ))).prod (M.popP ν)

/-- The discounted utility `e^{-ρσ} u(c)`. -/
noncomputable def prun (c : ℝ → IState × Path → ℝ) (q : ℝ × (IState × Path)) : ℝ :=
  exp (-(M.ρ * q.1)) * util M.γ (c q.1 q.2)

/-- `u(c) > -∞` almost everywhere, a restriction only when `γ ≥ 1`. -/
def PPos (μ : Measure (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) : Prop :=
  1 ≤ M.γ → ∀ᵐ q ∂μ, 0 < c q.1 q.2

open Classical in
/-- The payoff on `[0, ∞)`, `E ∫₀^∞ e^{-ρσ} u(c)`, in the extended sense. -/
noncomputable def JI (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : EReal :=
  if M.PPos (M.pmeasI ν) c ∧ Integrable (M.prun c) (M.pmeasI ν) then
    ((∫ q, M.prun c q ∂(M.pmeasI ν) : ℝ) : EReal)
  else ⊥

/-- The value of the problem on `[0, ∞)`. -/
noncomputable def VI (ν : Measure IState) : EReal :=
  ⨆ (c : ℝ → IState × Path → ℝ) (_ : IsPPlan c ∧ M.PFeasI ν c), M.JI ν c

lemma measurable_prun {c : ℝ → IState × Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable (M.prun c) :=
  (measurable_fst.const_mul M.ρ).neg.exp.mul ((measurable_util M.γ).comp hc)

lemma JI_eq {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (hp : M.PPos (M.pmeasI ν) c)
    (hi : Integrable (M.prun c) (M.pmeasI ν)) :
    M.JI ν c = ((∫ q, M.prun c q ∂(M.pmeasI ν) : ℝ) : EReal) := by
  classical
  unfold JI; rw [ite_eq_left ⟨hp, hi⟩]

lemma JI_ne_bot {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (h : M.JI ν c ≠ ⊥) :
    M.PPos (M.pmeasI ν) c ∧ Integrable (M.prun c) (M.pmeasI ν) := by
  classical
  unfold JI at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

lemma JI_le_VI {ν : Measure IState} {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c)
    (hf : M.PFeasI ν c) : M.JI ν c ≤ M.VI ν := by
  unfold VI
  exact le_iSup₂_of_le (f := fun (c : ℝ → IState × Path → ℝ) (_ : IsPPlan c ∧ M.PFeasI ν c) =>
    M.JI ν c) c ⟨hc, hf⟩ le_rfl

/-! ## Discounting along the rate path -/

section Tail

variable {M}

/-- The rate path equals `r∞` after `T`. -/
def Tail (M : Model) : Prop := ∀ s, M.T < s → M.r s = M.rinf

/-- The constant in `e^{-R(σ)} ≤ K_R e^{-r∞ σ}`. -/
noncomputable def KR (M : Model) : ℝ := exp ((M.rhat + M.rinf) * M.T)

lemma Dt0_eq (σ : ℝ) : M.Dt 0 σ = M.R σ := by simp [Dt, M.R_zero]

lemma R_le (σ : ℝ) (hσ : 0 ≤ σ) : M.R σ ≤ M.rhat * σ := by
  have := M.R_lip σ 0
  rw [M.R_zero, sub_zero, sub_zero, abs_of_nonneg hσ] at this
  exact le_trans (le_abs_self _) this

lemma neg_R_le (σ : ℝ) (hσ : 0 ≤ σ) : -M.R σ ≤ M.rhat * σ := by
  have := M.R_lip σ 0
  rw [M.R_zero, sub_zero, sub_zero, abs_of_nonneg hσ] at this
  exact le_trans (neg_le_abs _) this

lemma R_tail (htail : M.Tail) {σ : ℝ} (hσ : M.T ≤ σ) :
    M.R σ = M.R M.T + M.rinf * (σ - M.T) := by
  have h := M.R_sub σ M.T
  have e : ∫ u in M.T..σ, M.r u = ∫ u in M.T..σ, M.rinf := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => ?_)
    rw [uIoc_of_le hσ] at hu
    exact htail u hu.1
  rw [e, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

lemma exp_neg_R_le (htail : M.Tail) {σ : ℝ} (hσ : 0 ≤ σ) :
    exp (-M.R σ) ≤ M.KR * exp (-(M.rinf * σ)) := by
  unfold KR
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have hT := M.hT.le
  have hr := M.hrinf.le
  have hrh := M.rhat_nonneg
  rcases le_total σ M.T with h | h
  · have := M.neg_R_le σ hσ
    have : M.rhat * σ ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left h hrh
    nlinarith
  · rw [M.R_tail htail h]
    have := M.neg_R_le M.T hT
    nlinarith

lemma exp_neg_rho_le (htail : M.Tail) {σ : ℝ} (hσ : 0 ≤ σ) :
    exp (-(M.ρ * σ)) ≤ exp (M.rhat * M.T) * exp (-M.R σ) := by
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have hT := M.hT.le
  have hrh := M.rhat_nonneg
  have hρ := M.hρ.le
  rcases le_total σ M.T with h | h
  · have := M.R_le σ hσ
    have : M.rhat * σ ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left h hrh
    nlinarith
  · rw [M.R_tail htail h]
    have := M.R_le M.T hT
    have := M.hrinfρ
    nlinarith

/-- The bound on human wealth and the limit in the budget on `[0, ∞)`. -/
noncomputable def Yb (M : Model) : ℝ := M.y true * M.KR / M.rinf + (-M.abar) * M.KR

lemma Yb_nonneg : 0 ≤ M.Yb := by
  unfold Yb KR
  have := M.y_nonneg true
  have := M.hrinf
  have : 0 ≤ -M.abar := by linarith [M.habar]
  positivity

lemma integral_exp_neg_R_le (htail : M.Tail) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ τ in (0:ℝ)..σ, exp (-M.R τ) ≤ M.KR / M.rinf := by
  have hK : 0 ≤ M.KR := (exp_pos _).le
  calc ∫ τ in (0:ℝ)..σ, exp (-M.R τ) ≤ ∫ τ in (0:ℝ)..σ, M.KR * exp (-(M.rinf * τ)) := by
        refine intervalIntegral.integral_mono_on hσ ?_ ?_ fun τ hτ => M.exp_neg_R_le htail hτ.1
        · exact (M.continuous_R.neg.rexp).intervalIntegrable _ _
        · exact (by fun_prop : Continuous fun τ : ℝ => M.KR * exp (-(M.rinf * τ))).intervalIntegrable _ _
    _ = M.KR * ∫ τ in (0:ℝ)..σ, exp (-(M.rinf * τ)) := intervalIntegral.integral_const_mul _ _
    _ ≤ M.KR * (1 / M.rinf) := mul_le_mul_of_nonneg_left (integral_exp_neg_le M.hrinf hσ) hK
    _ = M.KR / M.rinf := by ring

/-- **The budget on `[0, ∞)` along a path.** Consumption deflated to date zero up to any date is
at most wealth above the limit plus a bound on human wealth and on the limit. -/
theorem budgetI (htail : M.Tail) {a σ : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hσ : 0 ≤ σ) (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 σ)
    (hw : M.abar ≤ wealth M.y (M.Dt 0) a j c σ ω) :
    ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * c τ ω ≤ (a - M.abar) + M.Yb := by
  have h := deflated_wealth_gen M.y (M.Dt 0) a j c σ ω
  have hD : ∀ τ, M.Dt 0 τ = M.R τ := Dt0_eq
  have hE : Continuous fun τ => exp (-M.Dt 0 τ) := (M.continuous_Dt 0).neg.rexp
  have hEc : IntervalIntegrable (fun τ => exp (-M.Dt 0 τ) * c τ ω) volume 0 σ :=
    hcI.continuousOn_mul hE.continuousOn
  have hEy := M.intervalIntegrable_ey_t 0 j ω 0 σ
  have hsplit : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * c τ ω := by
    rw [← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; ring
  rw [hsplit] at h
  have hy : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state j τ ω) ≤ M.y true * M.KR / M.rinf := by
    have h1 := intervalIntegral.integral_mono_on hσ hEy
      ((show Continuous fun τ => exp (-M.Dt 0 τ) * M.y true from
        hE.mul continuous_const).intervalIntegrable 0 σ)
      (fun τ _ => mul_le_mul_of_nonneg_left (M.y_le (state j τ ω)) (exp_pos _).le)
    rw [intervalIntegral.integral_mul_const] at h1
    have h2 := M.integral_exp_neg_R_le htail hσ
    simp only [hD] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 (M.y_nonneg true)
    have e : M.KR / M.rinf * M.y true = M.y true * M.KR / M.rinf := by ring
    simp only [hD]
    linarith
  have hlim : exp (-M.Dt 0 σ) * M.abar ≤ exp (-M.Dt 0 σ) * wealth M.y (M.Dt 0) a j c σ ω :=
    mul_le_mul_of_nonneg_left hw (exp_pos _).le
  have hexp : exp (-M.Dt 0 σ) ≤ M.KR := by
    rw [hD]
    have h1 : exp (-(M.rinf * σ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hrinf])
    calc exp (-M.R σ) ≤ M.KR * exp (-(M.rinf * σ)) := M.exp_neg_R_le htail hσ
      _ ≤ M.KR * 1 := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ = M.KR := mul_one _
  have ha0 : 0 ≤ -M.abar := by linarith [M.habar]
  have h2 : exp (-M.Dt 0 σ) * (-M.abar) ≤ M.KR * (-M.abar) := mul_le_mul_of_nonneg_right hexp ha0
  have e : exp (-M.Dt 0 σ) * wealth M.y (M.Dt 0) a j c σ ω =
      a + ((∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * c τ ω) := h
  unfold Yb
  nlinarith [exp_pos (-M.Dt 0 σ)]

/-- Along a feasible path, deflated consumption is integrable on `[0, ∞)`, bounded by wealth above
the limit plus `Yb`. -/
lemma consI_bound (htail : M.Tail) {a : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hc : IsPlan c) (hfeas : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => c τ ω) volume 0 σ ∧
      M.abar ≤ wealth M.y (M.Dt 0) a j c σ ω) :
    IntegrableOn (fun τ => exp (-M.Dt 0 τ) * c τ ω) (Ici 0) ∧
      ∫ τ in Ici 0, exp (-M.Dt 0 τ) * c τ ω ≤ (a - M.abar) + M.Yb :=
  integrableOn_Ici_of_bdd (fun τ _ => mul_nonneg (exp_pos _).le (hc.nonneg τ ω))
    (fun S hS => (hfeas S hS).1.continuousOn_mul (M.continuous_Dt 0).neg.rexp.continuousOn)
    (fun S hS => M.budgetI htail hS (hfeas S hS).1 (hfeas S hS).2)

/-- Discounted consumption along a feasible path. -/
lemma consRho_bound (htail : M.Tail) {a : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hc : IsPlan c) (hfeas : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => c τ ω) volume 0 σ ∧
      M.abar ≤ wealth M.y (M.Dt 0) a j c σ ω) :
    IntegrableOn (fun τ => exp (-(M.ρ * τ)) * c τ ω) (Ici 0) ∧
      ∫ τ in Ici 0, exp (-(M.ρ * τ)) * c τ ω ≤ exp (M.rhat * M.T) * ((a - M.abar) + M.Yb) := by
  obtain ⟨hg, hgle⟩ := M.consI_bound htail hc hfeas
  have hcm : Measurable fun τ => c τ ω := hc.meas.comp (measurable_id.prodMk measurable_const)
  have hle : ∀ τ ∈ Ici (0:ℝ), exp (-(M.ρ * τ)) * c τ ω ≤
      exp (M.rhat * M.T) * (exp (-M.Dt 0 τ) * c τ ω) := by
    intro τ hτ
    rw [Dt0_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (M.exp_neg_rho_le htail hτ) (hc.nonneg τ ω)
  have hh : IntegrableOn (fun τ => exp (-(M.ρ * τ)) * c τ ω) (Ici 0) := by
    refine (hg.const_mul (exp (M.rhat * M.T))).mono'
      ((by fun_prop : Measurable fun τ : ℝ => exp (-(M.ρ * τ))).mul hcm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hc.nonneg τ ω))]
    exact hle τ hτ
  refine ⟨hh, ?_⟩
  calc ∫ τ in Ici 0, exp (-(M.ρ * τ)) * c τ ω ≤
        ∫ τ in Ici 0, exp (M.rhat * M.T) * (exp (-M.Dt 0 τ) * c τ ω) :=
        setIntegral_mono_on hh (hg.const_mul _) measurableSet_Ici hle
    _ = exp (M.rhat * M.T) * ∫ τ in Ici 0, exp (-M.Dt 0 τ) * c τ ω := integral_const_mul _ _
    _ ≤ exp (M.rhat * M.T) * ((a - M.abar) + M.Yb) :=
        mul_le_mul_of_nonneg_left hgle (exp_pos _).le

/-- **The payoff on `[0, ∞)` along a path is bounded above**, by the dual bound
`u(c) ≤ H̃(λ) + λ c` and the budget. -/
theorem runI_le (htail : M.Tail) {a lam : ℝ} (hlam : 0 < lam) {j : Bool} {c : ℝ → Path → ℝ}
    {ω : Path} (hc : IsPlan c)
    (hfeas : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => c τ ω) volume 0 σ ∧
      M.abar ≤ wealth M.y (M.Dt 0) a j c σ ω)
    (hrun : IntegrableOn (fun σ => M.run c (σ, ω)) (Ici 0))
    (hpos : 1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Ici 0)), 0 < c σ ω) :
    ∫ σ in Ici 0, M.run c (σ, ω) ≤
      max (hstar M.γ lam) 0 / M.ρ + lam * (exp (M.rhat * M.T) * ((a - M.abar) + M.Yb)) := by
  obtain ⟨hh, hhle⟩ := M.consRho_bound htail hc hfeas
  have hE : IntegrableOn (fun τ : ℝ => exp (-(M.ρ * τ))) (Ici 0) := integrableOn_Ici_exp_neg M.hρ
  have hpos' : ∀ᵐ σ ∂(volume.restrict (Ici 0)), 1 ≤ M.γ → 0 < c σ ω := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hpos hγ] with σ hσ using fun _ => hσ
    · exact ae_of_all _ fun σ h => absurd h hγ
  have hdual : ∫ σ in Ici 0, M.run c (σ, ω) ≤
      ∫ σ in Ici 0, (hstar M.γ lam * exp (-(M.ρ * σ)) + lam * (exp (-(M.ρ * σ)) * c σ ω)) := by
    refine integral_mono_ae hrun ((hE.const_mul _).add (hh.const_mul _)) ?_
    filter_upwards [hpos'] with σ hσ
    have h1 := util_sub_le_hstar M.hγ hlam (hc.nonneg σ ω) hσ
    have he := exp_pos (-(M.ρ * σ))
    show exp (-(M.ρ * σ)) * util M.γ (c σ ω) ≤ _
    nlinarith
  rw [integral_add (hE.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul,
    integral_Ici_exp_neg M.hρ] at hdual
  have h1 : hstar M.γ lam * (1 / M.ρ) ≤ max (hstar M.γ lam) 0 / M.ρ := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) M.hρ.le
  have h2 := mul_le_mul_of_nonneg_left hhle hlam.le
  linarith

/-! ## The population problem: bounds -/

/-- The initial states lie in `[a̲, A₀]`. -/
def Supp (M : Model) (ν : Measure IState) (A0 : ℝ) : Prop :=
  ∀ᵐ x ∂ν, M.abar ≤ x.1 ∧ x.1 ≤ A0

lemma ae_popP_of_ae {ν : Measure IState} [IsProbabilityMeasure ν] {q : IState → Prop}
    (h : ∀ᵐ x ∂ν, q x) : ∀ᵐ p ∂(M.popP ν), q p.1 := by
  have e : (M.popP ν).map Prod.fst = ν := by
    unfold popP; rw [← Measure.fst, Measure.fst_compProd]
  rw [← e] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

lemma sec_run (c : ℝ → IState × Path → ℝ) (σ : ℝ) (p : IState × Path) :
    M.prun c (σ, p) = M.run (sec c p.1) (σ, p.2) := rfl

lemma ppos_ae {ν : Measure IState} [IsProbabilityMeasure ν] {c : ℝ → IState × Path → ℝ}
    (hc : IsPPlan c)
    (hpos : M.PPos (M.pmeasI ν) c) :
    ∀ᵐ p ∂(M.popP ν), 1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Ici (0:ℝ))), 0 < c σ p := by
  have hmeas : MeasurableSet {x : ℝ × (IState × Path) | 0 < c x.1 x.2} :=
    measurableSet_lt measurable_const hc.meas
  by_cases hγ : 1 ≤ M.γ
  · have h1 := Measure.ae_ae_of_ae_prod (hpos hγ)
    have h2 := (Measure.ae_ae_comm (μ := volume.restrict (Ici (0:ℝ))) (ν := M.popP ν)
      (p := fun σ p => 0 < c σ p) hmeas).mp h1
    filter_upwards [h2] with p hp using fun _ => hp
  · exact ae_of_all _ fun p h => absurd h hγ

/-- The bound on the payoff on `[0, ∞)` used throughout, with `λ = 1`. -/
noncomputable def JIbound (M : Model) (A0 : ℝ) : ℝ :=
  max (hstar M.γ 1) 0 / M.ρ + 1 * (exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb))

/-- **The payoff of every feasible plan is bounded above.** -/
theorem JI_le (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c)
    (hf : M.PFeasI ν c) : M.JI ν c ≤ ((M.JIbound A0 : ℝ) : EReal) := by
  by_cases h : M.JI ν c = ⊥
  · rw [h]; exact bot_le
  obtain ⟨hp, hi⟩ := M.JI_ne_bot h
  rw [M.JI_eq hp hi, EReal.coe_le_coe_iff, pmeasI, integral_prod_symm _ hi]
  have hb : ∀ᵐ p ∂(M.popP ν), ∫ σ in Ici 0, M.prun c (σ, p) ≤ M.JIbound A0 := by
    filter_upwards [hf, hi.prod_left_ae, M.ppos_ae hc hp, M.ae_popP_of_ae hsupp]
      with p hfp hrun hpos hA
    have := M.runI_le htail one_pos (hc.isPlan_sec p.1) (a := p.1.1) (j := p.1.2) (ω := p.2)
      hfp hrun hpos
    have e : ∫ σ in Ici 0, M.prun c (σ, p) = ∫ σ in Ici 0, M.run (sec c p.1) (σ, p.2) := rfl
    unfold JIbound
    have h2 : exp (M.rhat * M.T) * ((p.1.1 - M.abar) + M.Yb) ≤
        exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) :=
      mul_le_mul_of_nonneg_left (by linarith [hA.2]) (exp_pos _).le
    linarith
  have h1 := integral_mono_ae hi.integral_prod_right
    (integrable_const (μ := M.popP ν) (M.JIbound A0)) hb
  rwa [integral_const, probReal_univ, one_smul] at h1

/-- The plan that consumes disposable income. -/
noncomputable def pdisp : ℝ → IState × Path → ℝ := fun σ p => M.dispT 0 p.1.2 σ p.2

attribute [local irreducible] Model.dispT in
lemma isPPlan_pdisp : IsPPlan M.pdisp := by
  refine ⟨?_, fun σ p => ?_, fun σ hσ x ω ω' hn hn' hs => ?_⟩
  · have hG : Measurable fun q : Bool × (ℝ × Path) => Function.uncurry (M.dispT 0 q.1) q.2 :=
      measurable_from_prod_countable_right fun i => (M.isPlan_dispT 0 i).meas
    have hf : Measurable fun q : ℝ × (IState × Path) => (q.2.1.2, (q.1, q.2.2)) :=
      measurable_snd.fst.snd.prodMk (measurable_fst.prodMk measurable_snd.snd)
    have e : Function.uncurry M.pdisp = (fun q : Bool × (ℝ × Path) =>
        Function.uncurry (M.dispT 0 q.1) q.2) ∘ (fun q : ℝ × (IState × Path) =>
          (q.2.1.2, (q.1, q.2.2))) := by
      funext q; rfl
    rw [e]
    exact hG.comp hf
  · exact (M.isPlan_dispT 0 p.1.2).nonneg σ p.2
  · exact (M.isPlan_dispT 0 x.2).adapted σ hσ ω ω' hn hn' hs

lemma pdisp_feas {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0) :
    M.PFeasI ν M.pdisp := by
  filter_upwards [M.ae_popP_of_ae hsupp] with p hA
  intro σ hσ
  refine ⟨intervalIntegrable_dispInc (M.measurable_r_t 0) (M.r_t_bound 0) p.2 0 _, ?_⟩
  unfold pw
  rw [show sec M.pdisp p.1 = M.dispT 0 p.1.2 from rfl, M.wealth_dispT]
  have := exp_pos (M.Dt 0 σ)
  nlinarith [hA.1]

lemma pdisp_JI {ν : Measure IState} [IsProbabilityMeasure ν] :
    M.JI ν M.pdisp ≠ ⊥ := by
  have hpos : M.PPos (M.pmeasI ν) M.pdisp := fun _ =>
    ae_of_all _ fun q => lt_of_lt_of_le M.zlo_pos (M.dispT_bounds 0 q.2.1.2 q.1 q.2.2).1
  have hE : Integrable (fun q : ℝ × (IState × Path) => M.Ud * exp (-(M.ρ * q.1))) (M.pmeasI ν) := by
    have h1 : Integrable (fun σ : ℝ => M.Ud * exp (-(M.ρ * σ))) (volume.restrict (Ici 0)) :=
      (integrableOn_Ici_exp_neg M.hρ).const_mul _
    exact h1.comp_fst (ν := M.popP ν)
  have hi : Integrable (M.prun M.pdisp) (M.pmeasI ν) := by
    refine hE.mono' (M.measurable_prun isPPlan_pdisp.meas).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]
    unfold prun
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have := M.abs_util_dispT 0 q.2.1.2 q.1 q.2.2
    have he := exp_pos (-(M.ρ * q.1))
    unfold pdisp
    nlinarith
  rw [M.JI_eq hpos hi]; exact EReal.coe_ne_bot _

end Tail

end Model

end MFG.Household
