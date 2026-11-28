import MFGExistence.Step5Local

/-!
# Paths of a plan over `[0, h]`, and the right side of (18) as an expectation
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-- Facts about a plan along one path over `[0, h]` that hold almost surely. -/
structure PathOK (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (h : ℝ) (ω : Path) : Prop where
  int : IntervalIntegrable (fun τ => c τ ω) volume 0 h
  feas : M.abar ≤ wealth M.y (M.Dt t) a j c h ω
  intRun : IntegrableOn (fun σ => M.run c (σ, ω)) (Icc 0 h)
  pos : 1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 h)), 0 < c σ ω

lemma meas_eq_restrict (j : Bool) {h H : ℝ} (hhH : h ≤ H) :
    M.meas j h = (M.meas j H).restrict (Icc 0 h ×ˢ (univ : Set Path)) := by
  unfold meas
  rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Icc, max_self, min_eq_left hhH, Measure.restrict_univ]

lemma integrable_run_mono {j : Bool} {c : ℝ → Path → ℝ} {h H : ℝ} (hhH : h ≤ H)
    (hint : Integrable (M.run c) (M.meas j H)) : Integrable (M.run c) (M.meas j h) := by
  rw [M.meas_eq_restrict j hhH]; exact hint.restrict

lemma posCons_mono {j : Bool} {c : ℝ → Path → ℝ} {h H : ℝ} (hhH : h ≤ H)
    (hpos : M.PosCons (M.meas j H) c) : M.PosCons (M.meas j h) c := by
  intro hγ
  rw [M.meas_eq_restrict j hhH]; exact ae_restrict_of_ae (hpos hγ)

/-- A finite objective means the integrability conditions hold. -/
lemma obj_ne_bot {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ} (h : M.obj t a j c ≠ ⊥) :
    M.PosCons (M.meas j (M.T - t)) c ∧ Integrable (M.run c) (M.meas j (M.T - t)) ∧
      Integrable (M.term t a j c) (M.P j) := by
  classical
  unfold obj at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

lemma pathOK_ae {t a h : ℝ} {j : Bool} {c : ℝ → Path → ℝ} (hc : IsPlan c)
    (hf : M.FeasibleOn t (M.T - t) a j c) (hpos : M.PosCons (M.meas j h) c)
    (hint : Integrable (M.run c) (M.meas j h)) (hh : 0 ≤ h) (hhT : h ≤ M.T - t) :
    ∀ᵐ ω ∂(M.P j), M.PathOK t a j c h ω := by
  have hmeas : MeasurableSet {x : ℝ × Path | 0 < c x.1 x.2} :=
    measurableSet_lt measurable_const hc.meas
  have hposω : ∀ᵐ ω ∂(M.P j), 1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Icc 0 h)), 0 < c σ ω := by
    by_cases hγ : 1 ≤ M.γ
    · have h1 := Measure.ae_ae_of_ae_prod (hpos hγ)
      have h2 := (Measure.ae_ae_comm (μ := volume.restrict (Icc 0 h)) (ν := M.P j)
        (p := fun σ ω => 0 < c σ ω) hmeas).mp h1
      filter_upwards [h2] with ω hω using fun _ => hω
    · exact ae_of_all _ fun ω h => absurd h hγ
  filter_upwards [hf, hint.prod_left_ae, hposω] with ω ⟨hint', hw⟩ hrun hp
  refine ⟨hint'.mono_set ?_, hw h ⟨hh, hhT⟩, hrun, hp⟩
  rw [uIcc_of_le hh, uIcc_of_le (le_trans hh hhT)]
  exact Icc_subset_Icc le_rfl hhT

/-- The utility and continuation value along a path, the integrand of the right side of (18). -/
noncomputable def pathF (t a h : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (ω : Path) : ℝ :=
  (∫ σ in Icc 0 h, M.run c (σ, ω)) + exp (-(M.ρ * h)) * M.contVal j a t h c ω

lemma dppRhs_eq_integral {t a h : ℝ} {j : Bool} {c : ℝ → Path → ℝ}
    (hint : Integrable (M.run c) (M.meas j h)) (hcont : Integrable (M.contVal j a t h c) (M.P j)) :
    M.dppRhs j a t h c = ∫ ω, M.pathF t a h j c ω ∂(M.P j) ∧
      Integrable (M.pathF t a h j c) (M.P j) := by
  have h1 : Integrable (fun ω => ∫ σ in Icc 0 h, M.run c (σ, ω)) (M.P j) :=
    hint.integral_prod_right
  have h2 : Integrable (fun ω => exp (-(M.ρ * h)) * M.contVal j a t h c ω) (M.P j) :=
    hcont.const_mul _
  refine ⟨?_, h1.add h2⟩
  unfold dppRhs pathF
  rw [meas, integral_prod_symm _ hint, integral_add h1 h2, integral_const_mul]

/-! ## Wealth, income and consumption along a path -/

/-- Deflated consumption over `[0, h]`, at date zero prices. -/
noncomputable def Dc (t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) : ℝ :=
  ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * c τ ω

/-- Deflated income over `[0, h]`, at date zero prices. -/
noncomputable def Yinc (t h : ℝ) (j : Bool) (ω : Path) : ℝ :=
  ∫ τ in (0:ℝ)..h, exp (-M.R (t + τ)) * M.y (state j τ ω)

/-- Wealth at `t + h` at date zero prices. -/
noncomputable def Xh (t a h : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (ω : Path) : ℝ :=
  exp (-M.R (t + h)) * wealth M.y (M.Dt t) a j c h ω

lemma Xh_eq {t a h : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hc : IntervalIntegrable (fun τ => c τ ω) volume 0 h) :
    M.Xh t a h j c ω = exp (-M.R t) * a + M.Yinc t h j ω - M.Dc t h c ω :=
  M.deflated_wealth_split j a t h c ω hc

lemma contVal_eq_Xh (j : Bool) (a t h : ℝ) (c : ℝ → Path → ℝ) (ω : Path) :
    M.contVal j a t h c ω = M.W (state j h ω) (M.Xh t a h j c ω, t + h) :=
  M.contVal_eq_W j a t h c ω

lemma Dc_nonneg {t h : ℝ} {c : ℝ → Path → ℝ} {ω : Path} (hh : 0 ≤ h)
    (hc0 : ∀ σ, 0 ≤ c σ ω) : 0 ≤ M.Dc t h c ω :=
  intervalIntegral.integral_nonneg hh fun τ _ => mul_nonneg (exp_pos _).le (hc0 τ)

lemma Xh_mem_Q {t a h : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path}
    (hth : t + h ∈ Icc 0 M.T) (hf : M.abar ≤ wealth M.y (M.Dt t) a j c h ω) :
    (M.Xh t a h j c ω, t + h) ∈ M.setup.Q := by
  refine M.mem_Q_of hth ?_
  unfold Xh
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]; exact hf

/-- The deflated limit is at least `-ν`. -/
lemma neg_nu_le_g {s : ℝ} (hs : s ∈ Icc 0 M.T) : -M.setup.ν ≤ exp (-M.R s) * M.abar := by
  have h1 := (M.E_bounds hs).2
  have ha : 0 ≤ -M.abar := by linarith [M.habar]
  have : exp (-M.R s) * (-M.abar) ≤ exp (M.rhat * M.T) * (-M.abar) :=
    mul_le_mul_of_nonneg_right h1 ha
  show -(exp (M.setup.rhat * M.setup.T) * (-M.setup.abar)) ≤ _
  simp only [setup_rhat, setup_T]
  show -(exp (M.rhat * M.T) * (-M.abar)) ≤ exp (-M.R s) * M.abar
  linarith

lemma neg_nu_le_x {p : ℝ × ℝ} (hp : p ∈ M.setup.Q) : -M.setup.ν ≤ p.1 :=
  le_trans (M.neg_nu_le_g (M.mem_Q.mp hp).1) (M.mem_Q.mp hp).2

lemma nu_nonneg : 0 ≤ M.setup.ν := M.setup.ν_nonneg

/-- Comparing discounted and deflated consumption: if `ν ≤ κ e^{-R(t+σ)}` on `[0, h]`, then
`ν ∫₀ʰ e^{-ρσ} c ≤ κ ∫₀ʰ e^{-R(t+σ)} c`. -/
lemma J_le_kappa {t h ν κ : ℝ} {c : ℝ → Path → ℝ} {ω : Path} (hh : 0 ≤ h) (hν : 0 ≤ ν)
    (hc0 : ∀ σ, 0 ≤ c σ ω) (hc : IntervalIntegrable (fun τ => c τ ω) volume 0 h)
    (hk : ∀ σ ∈ Icc 0 h, ν ≤ κ * exp (-M.R (t + σ))) :
    ν * ∫ σ in Icc 0 h, exp (-(M.ρ * σ)) * c σ ω ≤ κ * M.Dc t h c ω := by
  have hcI : IntegrableOn (fun σ => c σ ω) (Icc 0 h) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mp hc
  have i0 : IntegrableOn (fun σ => exp (-(M.ρ * σ)) * c σ ω) (Icc 0 h) := by
    refine hcI.bdd_mul (c := 1) ?_ ?_
    · exact ((by fun_prop : Continuous fun σ : ℝ => exp (-(M.ρ * σ)))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.mpr (by nlinarith [M.hρ, hσ.1])
  have i1 : IntegrableOn (fun σ => ν * (exp (-(M.ρ * σ)) * c σ ω)) (Icc 0 h) := i0.const_mul ν
  have i2 : IntegrableOn (fun σ => κ * (exp (-M.R (t + σ)) * c σ ω)) (Icc 0 h) := by
    have := (hcI.continuousOn_mul (M.continuous_E t).continuousOn isCompact_Icc)
    exact this.const_mul κ
  rw [Dc, ← setIntegral_Icc_eq_intervalIntegral hh, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on i1 i2 measurableSet_Icc fun σ hσ => ?_
  have h1 : exp (-(M.ρ * σ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hσ.1])
  have h2 := hk σ hσ
  have h3 := hc0 σ
  have h4 : ν * exp (-(M.ρ * σ)) ≤ κ * exp (-M.R (t + σ)) := by nlinarith [exp_pos (-(M.ρ * σ))]
  nlinarith

end Model

end MFG.Household
