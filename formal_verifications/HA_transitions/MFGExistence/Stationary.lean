import MFGExistence.Reflection
import MFGExistence.Step5Super
import MFGExistence.Growth

/-!
# The stationary value `v∞`

The terminal value of the household problem is the value `v∞` of the stationary problem with the
constant rate `r∞`. This file proves the properties of `v∞` that Steps 1 and 2 of the proof of
Lemma 25 use: it is finite on `[a̲, ∞)` and nondecreasing.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ## Generic facts -/

lemma Dg_const (r σ : ℝ) : Dg (fun _ => r) σ = r * σ := by
  simp [Dg, intervalIntegral.integral_const, mul_comm]

/-- The disposable income plan is a plan when disposable income is nonnegative. -/
lemma isPlan_dispPlan {y : Bool → ℝ} {rr : ℝ → ℝ} {abar : ℝ} {j : Bool} (hm : Measurable rr)
    (hpos : ∀ s i, 0 ≤ y i + rr s * abar) : IsPlan (dispPlan y rr abar j) := by
  refine ⟨?_, fun σ ω => hpos σ _, fun σ hσ ω ω' _ _ h => ?_⟩
  · have h1 : Measurable fun p : ℝ × Path => y (state j p.1 p.2) :=
      (measurable_from_top (f := y)).comp (measurable_state j)
    exact h1.add ((hm.comp measurable_fst).mul_const _)
  · unfold dispPlan
    rw [state_eq_of_sameHist h ⟨hσ, le_rfl⟩]

namespace Primitives

variable (M : Primitives)

/-- On the band, disposable income at the limit is at least `z̲ > 0`. -/
lemma dispInc_ge (i : Bool) {r : ℝ} (hr : r ≤ M.rhi) : M.zlo ≤ M.y i + r * M.abar := by
  unfold zlo
  have h1 : M.y false ≤ M.y i := by cases i <;> simp [M.hy12.le]
  have h2 : M.rhi * M.abar ≤ r * M.abar := mul_le_mul_of_nonpos_right hr M.habar
  linarith

lemma dispInc_pos (i : Bool) {r : ℝ} (hr : r ≤ M.rhi) : 0 < M.y i + r * M.abar :=
  lt_of_lt_of_le M.zlo_pos (M.dispInc_ge i hr)

end Primitives

lemma measurable_util (γ : ℝ) : Measurable (util γ) := by
  unfold util
  split_ifs
  · exact Real.measurable_log
  · exact (measurable_id.pow_const _).div_const _

/-- Integrability on `[0, ∞)` from bounded partial integrals of a nonnegative function. -/
lemma integrableOn_Ici_of_bdd {g : ℝ → ℝ} {K : ℝ} (hg0 : ∀ τ, 0 ≤ τ → 0 ≤ g τ)
    (hgI : ∀ S, 0 ≤ S → IntervalIntegrable g volume 0 S)
    (hK : ∀ S, 0 ≤ S → ∫ τ in (0:ℝ)..S, g τ ≤ K) :
    IntegrableOn g (Ici 0) ∧ ∫ τ in Ici 0, g τ ≤ K := by
  have hIoc : ∀ S, IntegrableOn g (Ioc 0 (id S)) := by
    intro S
    rcases le_total 0 S with hS | hS
    · exact (hgI S hS).1
    · simp [Ioc_eq_empty (not_lt.mpr hS)]
  have hIoi : IntegrableOn g (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded K 0 (b := id) (l := atTop)
      hIoc tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
    have : ∫ x in (0:ℝ)..id S, ‖g x‖ = ∫ x in (0:ℝ)..S, g x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have hx' : x ∈ uIcc 0 S := hx
      rw [uIcc_of_le hS] at hx'
      simp only [Real.norm_eq_abs, abs_of_nonneg (hg0 x hx'.1)]
    rw [this]; exact hK S hS
  have hIci : IntegrableOn g (Ici 0) := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
  refine ⟨hIci, ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
  exact hK S hS

lemma integral_exp_neg_le {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) :
    ∫ τ in (0:ℝ)..σ, exp (-(r * τ)) ≤ 1 / r := by
  have hI : IntegrableOn (fun τ : ℝ => exp (-(r * τ))) (Ioi 0) := by
    have := exp_neg_integrableOn_Ioi 0 hr
    simpa [neg_mul] using this
  have hval : ∫ τ in Ioi (0:ℝ), exp (-(r * τ)) = 1 / r := by
    have := integral_exp_mul_Ioi (a := -r) (by linarith) 0
    simp only [neg_mul, mul_zero, exp_zero] at this
    rw [this]; field_simp
  rw [intervalIntegral.integral_of_le hσ, ← hval]
  exact setIntegral_mono_set hI (ae_of_all _ fun τ => (exp_pos _).le)
    (ae_of_all _ fun x hx => Ioc_subset_Ioi_self hx)

lemma integral_Ici_exp_neg {r : ℝ} (hr : 0 < r) : ∫ τ in Ici (0:ℝ), exp (-(r * τ)) = 1 / r := by
  rw [integral_Ici_eq_integral_Ioi]
  have := integral_exp_mul_Ioi (a := -r) (by linarith) 0
  simp only [neg_mul, mul_zero, exp_zero] at this
  rw [this]; field_simp

lemma integrableOn_Ici_exp_neg {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun τ : ℝ => exp (-(r * τ))) (Ici 0) := by
  refine (integrableOn_Ici_iff_integrableOn_Ioi).mpr ?_
  have := exp_neg_integrableOn_Ioi 0 hr
  simpa [neg_mul] using this

namespace Primitives

variable (M : Primitives)

lemma measurable_y_state (j : Bool) (ω : Path) : Measurable fun τ => M.y (state j τ ω) :=
  (measurable_from_top (f := M.y)).comp (measurable_state_time j ω)

lemma intervalIntegrable_ey (r : ℝ) (j : Bool) (ω : Path) (a b : ℝ) :
    IntervalIntegrable (fun τ => exp (-(r * τ)) * M.y (state j τ ω)) volume a b := by
  have hy : IntervalIntegrable (fun τ => M.y (state j τ ω)) volume a b := by
    refine (intervalIntegrable_const (c := M.y true)).mono_fun
      (M.measurable_y_state j ω).aestronglyMeasurable (ae_of_all _ fun τ => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (M.y_nonneg _), abs_of_nonneg (M.y_nonneg _)]
    exact M.y_le _
  exact hy.continuousOn_mul (by fun_prop : Continuous fun τ : ℝ => exp (-(r * τ))).continuousOn

/-- **The budget of the stationary problem along a path**: deflated consumption up to any date is
at most wealth above the limit plus human wealth, `∫₀^σ e^{-r∞τ} c ≤ (a - a̲) + y₂ / r∞`. -/
theorem budget_inf {a σ : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path} (hσ : 0 ≤ σ)
    (hcI : IntervalIntegrable (fun τ => c τ ω) volume 0 σ)
    (hw : M.abar ≤ wealth M.y (fun s => M.rinf * s) a j c σ ω) :
    ∫ τ in (0:ℝ)..σ, exp (-(M.rinf * τ)) * c τ ω ≤ (a - M.abar) + M.y true / M.rinf := by
  have h := deflated_wealth_gen M.y (fun s => M.rinf * s) a j c σ ω
  have hEc : IntervalIntegrable (fun τ => exp (-(M.rinf * τ)) * c τ ω) volume 0 σ :=
    hcI.continuousOn_mul (by fun_prop : Continuous fun τ : ℝ => exp (-(M.rinf * τ))).continuousOn
  have hEy := M.intervalIntegrable_ey M.rinf j ω 0 σ
  have hsplit : ∫ τ in (0:ℝ)..σ, exp (-(M.rinf * τ)) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-(M.rinf * τ)) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-(M.rinf * τ)) * c τ ω := by
    rw [← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; ring
  rw [hsplit] at h
  have hy : ∫ τ in (0:ℝ)..σ, exp (-(M.rinf * τ)) * M.y (state j τ ω) ≤ M.y true / M.rinf := by
    have h1 := intervalIntegral.integral_mono_on hσ hEy
      ((by fun_prop : Continuous fun τ : ℝ => exp (-(M.rinf * τ)) * M.y true).intervalIntegrable
        0 σ) (fun τ _ => mul_le_mul_of_nonneg_left (M.y_le _) (exp_pos _).le)
    have h2 := integral_exp_neg_le M.hrinf hσ
    rw [intervalIntegral.integral_mul_const] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 (M.y_nonneg true)
    have e : 1 / M.rinf * M.y true = M.y true / M.rinf := by ring
    linarith
  have hexp1 : exp (-(M.rinf * σ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hrinf])
  have hlim : exp (-(M.rinf * σ)) * M.abar ≤ exp (-(M.rinf * σ)) * wealth M.y (fun s => M.rinf * s) a j c σ ω :=
    mul_le_mul_of_nonneg_left hw (exp_pos _).le
  have habar : M.abar ≤ exp (-(M.rinf * σ)) * M.abar := by
    have := mul_le_mul_of_nonpos_right hexp1 M.habar; linarith
  linarith

lemma wealth_affine (D : ℝ → ℝ) (a a' : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (σ : ℝ) (ω : Path) :
    wealth M.y D a' j c σ ω = wealth M.y D a j c σ ω + exp (D σ) * (a' - a) := by
  unfold wealth; ring

lemma posCons_ae {μ : Measure ℝ} [SFinite μ] {j : Bool} {c : ℝ → Path → ℝ} (hc : IsPlan c)
    (hpos : 1 ≤ M.γ → ∀ᵐ p ∂(μ.prod (M.P j)), 0 < c p.1 p.2) :
    ∀ᵐ ω ∂(M.P j), 1 ≤ M.γ → ∀ᵐ σ ∂μ, 0 < c σ ω := by
  have hmeas : MeasurableSet {x : ℝ × Path | 0 < c x.1 x.2} :=
    measurableSet_lt measurable_const hc.meas
  by_cases hγ : 1 ≤ M.γ
  · have h1 := Measure.ae_ae_of_ae_prod (hpos hγ)
    have h2 := (Measure.ae_ae_comm (μ := μ) (ν := M.P j) (p := fun σ ω => 0 < c σ ω) hmeas).mp h1
    filter_upwards [h2] with ω hω using fun _ => hω
  · exact ae_of_all _ fun ω h => absurd h hγ

/-- The dual bound for the stationary problem along a path:
`∫₀^∞ e^{-ρσ} u(c) ≤ H̃(ν)⁺/ρ + ν ((a - a̲) + y₂/r∞)`. -/
theorem run_le_inf {a ν : ℝ} {j : Bool} {c : ℝ → Path → ℝ} {ω : Path} (hc : IsPlan c)
    (hν : 0 < ν)
    (hfeas : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => c τ ω) volume 0 σ ∧
      M.abar ≤ wealth M.y (fun s => M.rinf * s) a j c σ ω)
    (hrun : IntegrableOn (fun σ => M.run c (σ, ω)) (Ici 0))
    (hpos : 1 ≤ M.γ → ∀ᵐ σ ∂(volume.restrict (Ici 0)), 0 < c σ ω) :
    ∫ σ in Ici 0, M.run c (σ, ω) ≤
      max (hstar M.γ ν) 0 / M.ρ + ν * ((a - M.abar) + M.y true / M.rinf) := by
  set Bud := (a - M.abar) + M.y true / M.rinf
  have hcm : Measurable fun τ => c τ ω := hc.meas.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hg, hgle⟩ := integrableOn_Ici_of_bdd (g := fun τ => exp (-(M.rinf * τ)) * c τ ω)
    (K := Bud) (fun τ _ => mul_nonneg (exp_pos _).le (hc.nonneg τ ω))
    (fun S hS => (hfeas S hS).1.continuousOn_mul
      (by fun_prop : Continuous fun τ : ℝ => exp (-(M.rinf * τ))).continuousOn)
    (fun S hS => M.budget_inf hS (hfeas S hS).1 (hfeas S hS).2)
  -- discounting at `ρ > r∞`
  have hle : ∀ τ ∈ Ici (0:ℝ), exp (-(M.ρ * τ)) * c τ ω ≤ exp (-(M.rinf * τ)) * c τ ω := by
    intro τ hτ
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hc.nonneg τ ω)
    have := mul_le_mul_of_nonneg_right M.hrinfρ.le (show (0:ℝ) ≤ τ from hτ); linarith
  have hh : IntegrableOn (fun τ => exp (-(M.ρ * τ)) * c τ ω) (Ici 0) := by
    refine hg.mono' ((by fun_prop : Measurable fun τ : ℝ => exp (-(M.ρ * τ))).mul
      hcm).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hc.nonneg τ ω))]
    exact hle τ hτ
  have hhle : ∫ τ in Ici 0, exp (-(M.ρ * τ)) * c τ ω ≤ Bud :=
    le_trans (setIntegral_mono_on hh hg measurableSet_Ici hle) hgle
  -- the dual bound, pointwise
  have hE : IntegrableOn (fun τ : ℝ => exp (-(M.ρ * τ))) (Ici 0) := integrableOn_Ici_exp_neg M.hρ
  have hpos' : ∀ᵐ σ ∂(volume.restrict (Ici 0)), 1 ≤ M.γ → 0 < c σ ω := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hpos hγ] with σ hσ using fun _ => hσ
    · exact ae_of_all _ fun σ h => absurd h hγ
  have hdual : ∫ σ in Ici 0, M.run c (σ, ω) ≤
      ∫ σ in Ici 0, (hstar M.γ ν * exp (-(M.ρ * σ)) + ν * (exp (-(M.ρ * σ)) * c σ ω)) := by
    refine integral_mono_ae hrun ((hE.const_mul _).add (hh.const_mul _)) ?_
    filter_upwards [hpos'] with σ hσ
    have h1 := util_sub_le_hstar M.hγ hν (hc.nonneg σ ω) hσ
    have he := exp_pos (-(M.ρ * σ))
    show exp (-(M.ρ * σ)) * util M.γ (c σ ω) ≤ _
    nlinarith
  rw [integral_add (hE.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul,
    integral_Ici_exp_neg M.hρ] at hdual
  have h1 : hstar M.γ ν * (1 / M.ρ) ≤ max (hstar M.γ ν) 0 / M.ρ := by
    rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) M.hρ.le
  have h2 : ν * ∫ τ in Ici 0, exp (-(M.ρ * τ)) * c τ ω ≤ ν * Bud :=
    mul_le_mul_of_nonneg_left hhle hν.le
  linarith

/-- **Upper bound on `v∞`.** -/
theorem vinf_le (j : Bool) (a : ℝ) {ν : ℝ} (hν : 0 < ν) :
    M.vinf j a ≤
      ((max (hstar M.γ ν) 0 / M.ρ + ν * ((a - M.abar) + M.y true / M.rinf) : ℝ) : EReal) := by
  classical
  refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
  unfold objInf
  split_ifs with h
  · refine EReal.coe_le_coe_iff.mpr ?_
    rw [measInf, integral_prod_symm _ h.2]
    have hb : ∀ᵐ ω ∂(M.P j), ∫ σ in Ici 0, M.run c (σ, ω) ≤
        max (hstar M.γ ν) 0 / M.ρ + ν * ((a - M.abar) + M.y true / M.rinf) := by
      filter_upwards [hf, h.2.prod_left_ae, M.posCons_ae hc h.1] with ω hω hrun hpos
      exact M.run_le_inf hc hν hω hrun hpos
    have h1 := integral_mono_ae h.2.integral_prod_right
      (integrable_const (μ := M.P j)
        (max (hstar M.γ ν) 0 / M.ρ + ν * ((a - M.abar) + M.y true / M.rinf))) hb
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1
  · exact bot_le

lemma vinf_ne_top (j : Bool) (a : ℝ) : M.vinf j a ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (M.vinf_le j a one_pos)

lemma rinf_le_rhi : M.rinf ≤ M.rhi := M.hhi

lemma wealth_inf_eq_Dg : (fun s => M.rinf * s) = Dg (fun _ => M.rinf) := by
  funext σ; rw [Dg_const]

/-- The disposable income plan of the stationary problem. -/
noncomputable def dispInf (j : Bool) : ℝ → Path → ℝ := dispPlan M.y (fun _ => M.rinf) M.abar j

lemma isPlan_dispInf (j : Bool) : IsPlan (M.dispInf j) :=
  isPlan_dispPlan measurable_const fun _ i => (M.dispInc_pos i M.rinf_le_rhi).le

lemma dispInf_pos (j : Bool) (σ : ℝ) (ω : Path) : M.zlo ≤ M.dispInf j σ ω :=
  M.dispInc_ge _ M.rinf_le_rhi

lemma feasibleInf_disp (j : Bool) {a : ℝ} (ha : M.abar ≤ a) : M.FeasibleInf a j (M.dispInf j) := by
  refine ae_of_all _ fun ω σ hσ => ⟨?_, ?_⟩
  · have := intervalIntegrable_dispInc (y := M.y) (abar := M.abar) (j := j) (rr := fun _ => M.rinf)
      measurable_const (B := |M.rinf|) (fun _ => le_rfl) ω 0 σ
    exact this
  · rw [M.wealth_inf_eq_Dg]
    have h := wealth_disp (y := M.y) (rr := fun _ => M.rinf) (B := |M.rinf|) measurable_const
      (fun _ => le_rfl) M.abar a j σ ω
    unfold Dg
    rw [show dispPlan M.y (fun _ => M.rinf) M.abar j = M.dispInf j from rfl] at h
    rw [h]
    have := exp_pos (∫ s in (0:ℝ)..σ, (fun _ => M.rinf) s)
    nlinarith

/-- The disposable income plan has a finite objective in the stationary problem. -/
lemma objInf_disp_ne_bot (j : Bool) : M.objInf j (M.dispInf j) ≠ ⊥ := by
  classical
  have hP := M.isPlan_dispInf j
  set U := |util M.γ (M.y false + M.rinf * M.abar)| + |util M.γ (M.y true + M.rinf * M.abar)|
  have hint : Integrable (M.run (M.dispInf j)) (M.measInf j) := by
    have hg : Integrable (fun p : ℝ × Path => exp (-(M.ρ * p.1)) * 1 * U) (M.measInf j) :=
      ((integrableOn_Ici_exp_neg M.hρ).mul_prod (integrable_const (1:ℝ))).mul_const U
    refine hg.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul
        ((measurable_util M.γ).comp hP.meas)).aestronglyMeasurable
    · simp only [run, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      simp only [dispInf, dispPlan]
      cases state j p.1 p.2 <;> simp [U]
  have hpos : M.PosCons (M.measInf j) (M.dispInf j) :=
    fun _ => ae_of_all _ fun p => lt_of_lt_of_le M.zlo_pos (M.dispInf_pos j p.1 p.2)
  unfold objInf
  rw [ite_eq_left ⟨hpos, hint⟩]
  exact EReal.coe_ne_bot _

/-- The value of consuming disposable income forever, a lower bound for `v∞`. -/
noncomputable def L0 (j : Bool) : ℝ := (M.objInf j (M.dispInf j)).toReal

lemma objInf_disp_eq (j : Bool) : M.objInf j (M.dispInf j) = (M.L0 j : EReal) := by
  unfold L0
  have hb := M.objInf_disp_ne_bot j
  have ht : M.objInf j (M.dispInf j) ≠ ⊤ := by
    classical
    unfold objInf; split_ifs <;> simp
  rw [EReal.coe_toReal ht hb]

lemma L0_le_vinf (j : Bool) {a : ℝ} (ha : M.abar ≤ a) : (M.L0 j : EReal) ≤ M.vinf j a := by
  rw [← M.objInf_disp_eq j]
  exact le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.FeasibleInf a j c) =>
    M.objInf j c) (M.dispInf j) ⟨M.isPlan_dispInf j, M.feasibleInf_disp j ha⟩ le_rfl

lemma vinf_ne_bot (j : Bool) {a : ℝ} (ha : M.abar ≤ a) : M.vinf j a ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (M.L0_le_vinf j ha)

/-- `v∞` is nondecreasing in wealth. -/
lemma vinf_mono (j : Bool) {a a' : ℝ} (h : a ≤ a') : M.vinf j a ≤ M.vinf j a' := by
  refine iSup₂_le fun c ⟨hc, hf⟩ => le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ)
    (_ : IsPlan c ∧ M.FeasibleInf a' j c) => M.objInf j c) c ⟨hc, ?_⟩ le_rfl
  filter_upwards [hf] with ω hω σ hσ
  refine ⟨(hω σ hσ).1, ?_⟩
  rw [M.wealth_affine _ a a']
  have := (hω σ hσ).2
  have := exp_pos (M.rinf * σ)
  nlinarith

lemma vinf_toReal_bounds (j : Bool) {a : ℝ} (ha : M.abar ≤ a) {ν : ℝ} (hν : 0 < ν) :
    M.L0 j ≤ (M.vinf j a).toReal ∧
      (M.vinf j a).toReal ≤ max (hstar M.γ ν) 0 / M.ρ + ν * ((a - M.abar) + M.y true / M.rinf) := by
  have hb := M.vinf_ne_bot j ha
  have ht := M.vinf_ne_top j a
  constructor
  · have := M.L0_le_vinf j ha
    rw [← EReal.coe_toReal ht hb] at this
    exact EReal.coe_le_coe_iff.mp this
  · have := M.vinf_le j a hν
    rw [← EReal.coe_toReal ht hb] at this
    exact EReal.coe_le_coe_iff.mp this

/-- **`v∞` grows less than linearly in wealth.** -/
theorem vinf_growth : ∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ j a, M.abar ≤ a →
    |(M.vinf j a).toReal| ≤ C * (1 + (a - M.abar) ^ ϑ) := by
  obtain ⟨C, ϑ, hC, hϑ0, hϑ1, h⟩ := growth_of_dual (γ := M.γ) (A := 1 / M.ρ)
    (K := M.y true / M.rinf) (L := min (M.L0 false) (M.L0 true)) (E := 1) M.hγ
    (by have := M.hρ; positivity) (div_nonneg (M.y_nonneg true) M.hrinf.le) one_pos
  refine ⟨C, ϑ, hC, hϑ0, hϑ1, fun j a ha => h (a - M.abar) _ (by linarith) ?_ fun ν hν => ?_⟩
  · have := (M.vinf_toReal_bounds j ha one_pos).1
    cases j
    · exact le_trans (min_le_left _ _) this
    · exact le_trans (min_le_right _ _) this
  · have := (M.vinf_toReal_bounds j ha hν).2
    rw [one_div_mul_eq_div, one_mul]; exact this

end Primitives

/-- The utility lost by cutting consumption to disposable income `d ≥ z̲ > 0` at the limit:
`u(c̃) ≥ u(c) - z̲^{-γ} (c - c̃)`, and `u(c̃) ≤ u(c)`. -/
lemma util_cut {γ c d z : ℝ} (hγ : 0 < γ) (hc : 0 ≤ c) (hc' : 1 ≤ γ → 0 < c) (hz : 0 < z)
    (hd : z ≤ d) (P : Prop) [Decidable P] :
    util γ c - z ^ (-γ) * (c - (c - if P then max (c - d) 0 else 0)) ≤
      util γ (c - if P then max (c - d) 0 else 0) ∧
    util γ (c - if P then max (c - d) 0 else 0) ≤ util γ c := by
  have hd0 : 0 < d := lt_of_lt_of_le hz hd
  split_ifs with hP
  · rcases le_total (c - d) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h, show c - (c - d) = d by ring]
      have ht := util_le_tangent hγ hd0 hc hc'
      have hr : d ^ (-γ) ≤ z ^ (-γ) := rpow_le_rpow_of_nonpos hz hd (by linarith)
      constructor
      · have := mul_le_mul_of_nonneg_right hr h
        nlinarith
      · exact util_mono hγ hd0 (by linarith)
  · simp

/-- Integrability on a product from integrability and bounded integrals of the sections. -/
lemma integrable_prod_of_sections {μ : Measure ℝ} [SFinite μ] {ν : Measure Path}
    [IsProbabilityMeasure ν] {f : ℝ × Path → ℝ} {K : ℝ} (hf : Measurable f)
    (h : ∀ᵐ ω ∂ν, Integrable (fun σ => f (σ, ω)) μ ∧ ∫ σ, ‖f (σ, ω)‖ ∂μ ≤ K) :
    Integrable f (μ.prod ν) := by
  refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr ⟨h.mono fun ω hω => hω.1, ?_⟩
  refine Integrable.mono' (integrable_const |K|) ?_ ?_
  · exact (hf.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
  · filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact le_trans hω.2 (le_abs_self K)

namespace Primitives

variable (M : Primitives)

/-- The reflected plan of the stationary problem. -/
noncomputable def reflInf (j : Bool) (a : ℝ) (c : ℝ → Path → ℝ) : ℝ → Path → ℝ :=
  reflPlan M.y (fun _ => M.rinf) M.abar j a c

lemma hpos_inf : ∀ (_ : ℝ) (i : Bool), 0 ≤ M.y i + M.rinf * M.abar :=
  fun _ i => (M.dispInc_pos i M.rinf_le_rhi).le

lemma Dg_inf (σ : ℝ) : Dg (fun _ => M.rinf) σ = M.rinf * σ := Dg_const _ _

lemma reflInf_ge (j : Bool) (a : ℝ) {c : ℝ → Path → ℝ} (hc : IsPlan c) (σ : ℝ) (ω : Path) :
    min (c σ ω) M.zlo ≤ M.reflInf j a c σ ω := by
  unfold reflInf reflPlan
  have hd := M.dispInc_ge (state j σ ω) M.rinf_le_rhi
  split_ifs
  · rcases le_total (c σ ω - dispInc M.y (fun _ => M.rinf) M.abar j σ ω) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]
      unfold dispInc at h ⊢
      exact le_trans (min_le_right _ _) (by linarith)
  · simp

/-- The deflated consumption cut of the reflected plan of the stationary problem along a path
is integrable on `[0, ∞)`, with integral at most `Δ`. -/
lemma cut_bound (j : Bool) {a Δ : ℝ} (hΔ : 0 ≤ Δ) (ha : M.abar ≤ a) {c : ℝ → Path → ℝ}
    (hc : IsPlan c) {ω : Path}
    (hω : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => c τ ω) volume 0 σ ∧
      M.abar ≤ wealth M.y (fun s => M.rinf * s) (a + Δ) j c σ ω) :
    IntegrableOn (fun σ => exp (-(M.ρ * σ)) * (c σ ω - M.reflInf j a c σ ω)) (Ici 0) ∧
      ∫ σ in Ici 0, exp (-(M.ρ * σ)) * (c σ ω - M.reflInf j a c σ ω) ≤ Δ := by
  have hP := isPlan_reflPlan (y := M.y) (j := j) (a := a) (rr := fun _ => M.rinf)
    measurable_const (B := |M.rinf|) (fun _ => le_rfl) M.hpos_inf hc
  have hnn : ∀ σ, 0 ≤ c σ ω - M.reflInf j a c σ ω := by
    intro σ; unfold reflInf reflPlan; split_ifs <;> simp
  have hDg : ∀ τ, Dg (fun _ => M.rinf) τ = M.rinf * τ := M.Dg_inf
  obtain ⟨hg, hgle⟩ := integrableOn_Ici_of_bdd
    (g := fun σ => exp (-(M.rinf * σ)) * (c σ ω - M.reflInf j a c σ ω)) (K := Δ)
    (fun σ _ => mul_nonneg (exp_pos _).le (hnn σ))
    (fun S hS => by
      have h1 := (hω S hS).1
      have h2 := intervalIntegrable_reflPlan (y := M.y) (j := j) (a := a) (rr := fun _ => M.rinf)
        measurable_const (B := |M.rinf|) (fun _ => le_rfl) M.hpos_inf hc h1
      exact (h1.sub h2).continuousOn_mul
        (by fun_prop : Continuous fun τ : ℝ => exp (-(M.rinf * τ))).continuousOn)
    (fun S hS => by
      have hcut := integral_cut_eq (y := M.y) (abar := M.abar) (j := j) (a := a)
        (rr := fun _ => M.rinf) measurable_const (B := |M.rinf|) (fun _ => le_rfl) hS ha
        (hω S hS).1 ⟨hS, le_rfl⟩
      simp only [hDg] at hcut
      have hfe : ∀ σ ∈ Icc 0 S, M.abar ≤ wealth M.y (Dg fun _ => M.rinf) (a + Δ) j c σ ω := by
        intro σ hσ
        rw [← M.wealth_inf_eq_Dg]; exact (hω σ hσ.1).2
      have hle := ellR_le (y := M.y) (abar := M.abar) (j := j) (a := a) (rr := fun _ => M.rinf)
        measurable_const (B := |M.rinf|) (fun _ => le_rfl) hΔ (hω S hS).1 hfe ⟨hS, le_rfl⟩
      unfold reflInf
      linarith)
  have hle : ∀ σ ∈ Ici (0:ℝ), exp (-(M.ρ * σ)) * (c σ ω - M.reflInf j a c σ ω) ≤
      exp (-(M.rinf * σ)) * (c σ ω - M.reflInf j a c σ ω) := by
    intro σ hσ
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hnn σ)
    have := mul_le_mul_of_nonneg_right M.hrinfρ.le (show (0:ℝ) ≤ σ from hσ); linarith
  have hm : Measurable fun σ => exp (-(M.ρ * σ)) * (c σ ω - M.reflInf j a c σ ω) :=
    (by fun_prop : Measurable fun σ : ℝ => exp (-(M.ρ * σ))).mul
      ((hc.meas.comp (measurable_id.prodMk measurable_const)).sub
        (hP.meas.comp (measurable_id.prodMk measurable_const)))
  have hI : IntegrableOn (fun σ => exp (-(M.ρ * σ)) * (c σ ω - M.reflInf j a c σ ω)) (Ici 0) := by
    refine hg.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with σ hσ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hnn σ))]
    exact hle σ hσ
  exact ⟨hI, le_trans (setIntegral_mono_on hI hg measurableSet_Ici hle) hgle⟩

set_option maxHeartbeats 1000000 in
/-- **`v∞` is Lipschitz in wealth**, by the reflection argument: from `a` the household can follow
a plan of `a' = a + Δ` and cut consumption to disposable income at the limit, which costs at most
`z̲^{-γ} Δ` because `ρ > r∞`. -/
theorem vinf_lip_ereal (j : Bool) {a a' : ℝ} (ha : M.abar ≤ a) (haa : a ≤ a') :
    M.vinf j a' ≤ M.vinf j a + ((M.zlo ^ (-M.γ) * (a' - a) : ℝ) : EReal) := by
  classical
  refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = a' - a := ⟨_, rfl⟩
  have hΔ : 0 ≤ Δ := by rw [hΔdef]; linarith
  have ha' : a' = a + Δ := by rw [hΔdef]; ring
  rw [← hΔdef]
  obtain ⟨K, hKdef⟩ : ∃ K, K = M.zlo ^ (-M.γ) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact (rpow_pos_of_pos M.zlo_pos _).le
  rw [← hKdef]
  unfold objInf
  split_ifs with h
  swap
  · exact bot_le
  obtain ⟨hpos, hint⟩ := h
  set c' := M.reflInf j a c with hc'def
  have hP : IsPlan c' := isPlan_reflPlan (y := M.y) (j := j) (a := a) (rr := fun _ => M.rinf)
    measurable_const (B := |M.rinf|) (fun _ => le_rfl) M.hpos_inf hc
  -- feasibility of the reflected plan from `a`
  have hf' : M.FeasibleInf a j c' := by
    filter_upwards [hf] with ω hω σ hσ
    refine ⟨intervalIntegrable_reflPlan (y := M.y) (j := j) (a := a) (rr := fun _ => M.rinf)
      measurable_const (B := |M.rinf|) (fun _ => le_rfl) M.hpos_inf hc (hω σ hσ).1, ?_⟩
    rw [M.wealth_inf_eq_Dg]
    exact abar_le_wealth_reflPlan (Δ := Δ) measurable_const (B := |M.rinf|) (fun _ => le_rfl)
      M.hpos_inf hc hσ ha (hω σ hσ).1 ⟨hσ, le_rfl⟩
  -- the consumption cut is integrable, with integral at most `Δ`
  set cut : ℝ × Path → ℝ := fun p => exp (-(M.ρ * p.1)) * (c p.1 p.2 - c' p.1 p.2) with hcutdef
  have hcutm : Measurable cut :=
    (by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul (hc.meas.sub hP.meas)
  have hsec : ∀ᵐ ω ∂(M.P j), Integrable (fun σ => cut (σ, ω)) (volume.restrict (Ici 0)) ∧
      ∫ σ, ‖cut (σ, ω)‖ ∂(volume.restrict (Ici 0)) ≤ Δ := by
    filter_upwards [hf] with ω hω
    have hω' : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => c τ ω) volume 0 σ ∧
        M.abar ≤ wealth M.y (fun s => M.rinf * s) (a + Δ) j c σ ω := by
      intro σ hσ; rw [← ha']; exact hω σ hσ
    obtain ⟨hI, hle⟩ := M.cut_bound j hΔ ha hc hω'
    refine ⟨hI, ?_⟩
    have hnn : ∀ σ, 0 ≤ cut (σ, ω) := by
      intro σ; simp only [hcutdef]
      refine mul_nonneg (exp_pos _).le ?_
      simp only [hc'def, reflInf, reflPlan]; split_ifs <;> simp
    have : ∫ σ, ‖cut (σ, ω)‖ ∂(volume.restrict (Ici 0)) = ∫ σ in Ici 0, cut (σ, ω) := by
      congr 1; funext σ; rw [Real.norm_eq_abs, abs_of_nonneg (hnn σ)]
    rw [this]; exact hle
  have hcutI : Integrable cut (M.measInf j) := integrable_prod_of_sections hcutm hsec
  have hcutle : ∫ p, cut p ∂(M.measInf j) ≤ Δ := by
    rw [measInf, integral_prod_symm _ hcutI]
    have h1 := integral_mono_ae hcutI.integral_prod_right (integrable_const (μ := M.P j) Δ)
      (by filter_upwards [hsec] with ω hω
          exact le_trans (le_abs_self _) (le_trans (abs_integral_le_integral_abs) (by
            simpa [Real.norm_eq_abs] using hω.2)))
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1
  -- pointwise comparison of utilities
  have hcmp : ∀ᵐ p ∂(M.measInf j), M.run c p - K * cut p ≤ M.run c' p ∧ M.run c' p ≤ M.run c p := by
    have hpos' : ∀ᵐ p ∂(M.measInf j), 1 ≤ M.γ → 0 < c p.1 p.2 := by
      by_cases hγ : 1 ≤ M.γ
      · filter_upwards [hpos hγ] with p hp using fun _ => hp
      · exact ae_of_all _ fun p h => absurd h hγ
    filter_upwards [hpos'] with p hp
    have hd := M.dispInc_ge (state j p.1 p.2) M.rinf_le_rhi
    obtain ⟨h1, h2⟩ := util_cut M.hγ (hc.nonneg p.1 p.2) hp M.zlo_pos hd
      (0 ≤ p.1 ∧ ellR M.y (fun _ => M.rinf) M.abar j a c p.1 p.2 =
        GR M.y (fun _ => M.rinf) M.abar j a c p.1 p.2)
    have he := exp_pos (-(M.ρ * p.1))
    simp only [run, hcutdef, hc'def, reflInf, reflPlan, dispInc] at h1 h2 ⊢
    constructor
    · rw [← hKdef] at h1; nlinarith
    · nlinarith
  have hint' : Integrable (M.run c') (M.measInf j) := by
    refine (hint.abs.add (hcutI.const_mul K)).mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1))).mul
        ((measurable_util M.γ).comp hP.meas)).aestronglyMeasurable
    · filter_upwards [hcmp] with p hp
      rw [Real.norm_eq_abs, abs_le]
      simp only [Pi.add_apply]
      constructor
      · have := neg_abs_le (M.run c p); linarith [hp.1]
      · have := le_abs_self (M.run c p)
        have : 0 ≤ K * cut p := mul_nonneg hK (by
          simp only [hcutdef]; refine mul_nonneg (exp_pos _).le ?_
          simp only [hc'def, reflInf, reflPlan]; split_ifs <;> simp)
        linarith [hp.2]
  have hposc' : M.PosCons (M.measInf j) c' := by
    intro hγ
    filter_upwards [hpos hγ] with p hp
    exact lt_of_lt_of_le (lt_min hp M.zlo_pos) (M.reflInf_ge j a hc p.1 p.2)
  have hobj' : M.objInf j c' = ((∫ p, M.run c' p ∂(M.measInf j) : ℝ) : EReal) := by
    unfold objInf; rw [ite_eq_left ⟨hposc', hint'⟩]
  have hle' : M.objInf j c' ≤ M.vinf j a :=
    le_iSup₂_of_le (f := fun (c : ℝ → Path → ℝ) (_ : IsPlan c ∧ M.FeasibleInf a j c) =>
      M.objInf j c) c' ⟨hP, hf'⟩ le_rfl
  have hineq : ∫ p, M.run c p ∂(M.measInf j) ≤ ∫ p, M.run c' p ∂(M.measInf j) + K * Δ := by
    have h1 : ∫ p, (M.run c p - K * cut p) ∂(M.measInf j) ≤ ∫ p, M.run c' p ∂(M.measInf j) :=
      integral_mono_ae (hint.sub (hcutI.const_mul K)) hint' (hcmp.mono fun p hp => hp.1)
    rw [integral_sub hint (hcutI.const_mul K), integral_const_mul] at h1
    have := mul_le_mul_of_nonneg_left hcutle hK
    linarith
  calc ((∫ p, M.run c p ∂(M.measInf j) : ℝ) : EReal)
      ≤ ((∫ p, M.run c' p ∂(M.measInf j) + K * Δ : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hineq
    _ = M.objInf j c' + ((K * Δ : ℝ) : EReal) := by rw [hobj', EReal.coe_add]
    _ ≤ M.vinf j a + ((K * Δ : ℝ) : EReal) := add_le_add hle' le_rfl

/-- **`v∞` is Lipschitz in wealth**, with constant `z̲^{-γ}`. -/
theorem vinf_lip (j : Bool) {a a' : ℝ} (ha : M.abar ≤ a) (haa : a ≤ a') :
    (M.vinf j a').toReal - (M.vinf j a).toReal ≤ M.zlo ^ (-M.γ) * (a' - a) := by
  have h := M.vinf_lip_ereal j ha haa
  have hb := M.vinf_ne_bot j ha
  have ht := M.vinf_ne_top j a
  have hb' := M.vinf_ne_bot j (le_trans ha haa)
  have ht' := M.vinf_ne_top j a'
  rw [← EReal.coe_toReal ht hb, ← EReal.coe_toReal ht' hb', ← EReal.coe_add] at h
  have := EReal.coe_le_coe_iff.mp h
  linarith

end Primitives

end MFG.Household
