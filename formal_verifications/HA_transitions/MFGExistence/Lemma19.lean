import MFGExistence.Cesaro
import MFGExistence.Standard

/-!
# Lemma 19 (ii): existence and uniqueness of the optimal plan

This file proves that the problem on `[0, ∞)` of `Population.lean` has an optimal plan, by the
argument of the proof of Lemma 19 (ii): Komlós's theorem gives a subsequence of a maximizing
sequence whose Cesàro means converge almost everywhere; the limit is a feasible plan by Fatou's
lemma, path by path; and its payoff is at least the limit of the payoffs, by Fatou's lemma
applied to `H̃(λ) + λ c - u(c) ≥ 0` (the dual bound), which replaces the uniform integrability
argument of the paper. Uniqueness follows from strict concavity.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Limits of utility -/

lemma tendsto_util_atBot {γ : ℝ} (hγ : 1 ≤ γ) : Tendsto (util γ) (𝓝[>] 0) atBot := by
  by_cases h1 : γ = 1
  · subst h1
    have e : util 1 = Real.log := funext util_one
    rw [e]; exact Real.tendsto_log_nhdsGT_zero
  · have hγ' : 1 < γ := lt_of_le_of_ne hγ (Ne.symm h1)
    have e : util γ = fun c => -(c ^ (1 - γ) / (γ - 1)) := by
      funext c; rw [util_ne_one h1]
      have : (1 - γ) = -(γ - 1) := by ring
      rw [this, div_neg]
    rw [e]
    exact tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_neg_nhdsGT_zero (y := 1 - γ) (by linarith)).atTop_div_const (by linarith))

lemma util_continuousAt {γ c : ℝ} (hc : 0 < c) : ContinuousAt (util γ) c :=
  continuousOn_util.continuousAt (Ioi_mem_nhds hc)

lemma util_continuous_of_lt_one {γ : ℝ} (hγ1 : γ < 1) : Continuous (util γ) := by
  have e : util γ = fun c => c ^ (1 - γ) / (1 - γ) := funext (util_ne_one (ne_of_lt hγ1))
  rw [e]
  exact (continuous_iff_continuousAt.mpr fun x =>
    Real.continuousAt_rpow_const x (1 - γ) (Or.inr (by linarith))).div_const _

/-- An almost everywhere statement on a product, with the order of the factors swapped. -/
lemma ae_ae_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite μ] [SFinite ν] {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) := by
  have h' : ∀ᵐ w ∂ν.prod μ, p w.swap := by
    rw [← Measure.prod_swap]
    have e : Measure.map Prod.swap (μ.prod ν) =
        Measure.map (MeasurableEquiv.prodComm (α := α) (β := β)) (μ.prod ν) := rfl
    rw [e, ae_iff, MeasurableEquiv.map_apply]
    have : (MeasurableEquiv.prodComm (α := α) (β := β)) ⁻¹' {w : β × α | ¬p w.swap} =
        {z : α × β | ¬p z} := by
      ext z; simp [MeasurableEquiv.prodComm, Prod.swap]
    rw [this]; exact ae_iff.mp h
  exact Measure.ae_ae_of_ae_prod h'

namespace Model

variable (M : Model)

/-! ## A finite measure for Komlós's theorem -/

/-- The weight `e^{-(r̂+1)σ}` on dates. -/
noncomputable def wt (M : Model) : ℝ → ℝ≥0∞ := fun σ => ENNReal.ofReal (exp (-((M.rhat + 1) * σ)))

lemma measurable_wt : Measurable M.wt :=
  ((by fun_prop : Continuous fun σ : ℝ => exp (-((M.rhat + 1) * σ))).measurable).ennreal_ofReal

/-- Dates weighted by `e^{-(r̂+1)σ}`. -/
noncomputable def timeW (M : Model) : Measure ℝ := (volume.restrict (Ici (0:ℝ))).withDensity M.wt

instance : IsFiniteMeasure M.timeW := by
  unfold timeW wt
  have hκ : 0 < M.rhat + 1 := by linarith [M.rhat_nonneg]
  exact isFiniteMeasure_withDensity_ofReal (integrableOn_Ici_exp_neg hκ).2

lemma volIci_ac_timeW : volume.restrict (Ici (0:ℝ)) ≪ M.timeW :=
  withDensity_absolutelyContinuous' M.measurable_wt.aemeasurable
    (ae_of_all _ fun σ => by simp [wt, exp_pos])

/-- The measure of Komlós's theorem: weighted dates and households. -/
noncomputable def lamW (ν : Measure IState) : Measure (ℝ × (IState × Path)) :=
  M.timeW.prod (M.popP ν)

instance (ν : Measure IState) [IsProbabilityMeasure ν] : IsFiniteMeasure (M.lamW ν) := by
  unfold lamW; infer_instance

lemma pmeasI_ac_lamW (ν : Measure IState) [IsProbabilityMeasure ν] : M.pmeasI ν ≪ M.lamW ν :=
  Measure.AbsolutelyContinuous.prod M.volIci_ac_timeW Measure.AbsolutelyContinuous.rfl

variable {M}

lemma exp_neg_weight_le {σ : ℝ} (hσ : 0 ≤ σ) : exp (-((M.rhat + 1) * σ)) ≤ exp (-M.Dt 0 σ) := by
  refine exp_le_exp.mpr ?_
  rw [Dt0_eq]
  have := M.R_le σ hσ
  nlinarith

/-- **Feasible plans are bounded in `L¹`** of the weighted measure. -/
theorem integrable_lamW (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) :
    Integrable (fun q : ℝ × (IState × Path) => c q.1 q.2) (M.lamW ν) ∧
      ∫ q, |c q.1 q.2| ∂(M.lamW ν) ≤ (A0 - M.abar) + M.Yb := by
  have hm : Measurable fun q : ℝ × (IState × Path) => c q.1 q.2 := hc.meas
  have hb0 : 0 ≤ (A0 - M.abar) + M.Yb := by
    have := Yb_nonneg (M := M)
    have : ∀ᵐ x ∂ν, M.abar ≤ x.1 ∧ x.1 ≤ A0 := hsupp
    obtain ⟨x, hx⟩ := this.exists
    linarith [hx.1, hx.2]
  have hlin : ∫⁻ q, ‖c q.1 q.2‖ₑ ∂(M.lamW ν) ≤ ENNReal.ofReal ((A0 - M.abar) + M.Yb) := by
    have e1 : ∀ q : ℝ × (IState × Path), ‖c q.1 q.2‖ₑ = ENNReal.ofReal (c q.1 q.2) :=
      fun q => Real.eNorm_eq_ofReal (hc.nonneg q.1 q.2)
    simp only [e1]
    unfold lamW
    rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
    calc ∫⁻ p, ∫⁻ σ, ENNReal.ofReal (c σ p) ∂M.timeW ∂(M.popP ν)
        ≤ ∫⁻ _p, ENNReal.ofReal ((A0 - M.abar) + M.Yb) ∂(M.popP ν) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hfp hA
          have hcp : Measurable fun σ => c σ p := hc.meas.comp (measurable_id.prodMk measurable_const)
          unfold timeW
          rw [lintegral_withDensity_eq_lintegral_mul _ M.measurable_wt hcp.ennreal_ofReal]
          obtain ⟨hI, hle⟩ := M.consI_bound htail (hc.isPlan_sec p.1) (a := p.1.1) (j := p.1.2)
            (ω := p.2) hfp
          calc ∫⁻ σ, (M.wt * fun σ => ENNReal.ofReal (c σ p)) σ ∂(volume.restrict (Ici 0))
              ≤ ∫⁻ σ, ENNReal.ofReal (exp (-M.Dt 0 σ) * c σ p) ∂(volume.restrict (Ici 0)) := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ici] with σ hσ
                simp only [Pi.mul_apply, wt]
                rw [← ENNReal.ofReal_mul (exp_pos _).le]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_right (exp_neg_weight_le hσ) (hc.nonneg σ p))
            _ = ENNReal.ofReal (∫ σ in Ici 0, exp (-M.Dt 0 σ) * c σ p) :=
                (ofReal_integral_eq_lintegral_ofReal hI
                  (ae_of_all _ fun σ => mul_nonneg (exp_pos _).le (hc.nonneg σ p))).symm
            _ ≤ ENNReal.ofReal ((A0 - M.abar) + M.Yb) :=
                ENNReal.ofReal_le_ofReal (le_trans hle (by linarith [hA.2]))
      _ = ENNReal.ofReal ((A0 - M.abar) + M.Yb) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hint : Integrable (fun q : ℝ × (IState × Path) => c q.1 q.2) (M.lamW ν) :=
    ⟨hm.aestronglyMeasurable, lt_of_le_of_lt hlin ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  have e : ∫ q, |c q.1 q.2| ∂(M.lamW ν) = (∫⁻ q, ‖c q.1 q.2‖ₑ ∂(M.lamW ν)).toReal := by
    rw [← integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  rw [e]
  exact ENNReal.toReal_le_of_le_ofReal hb0 hlin

/-! ## The limit of Cesàro means -/

/-- **Komlós step.** A sequence of feasible plans has a subsequence whose Cesàro means converge
almost everywhere to a plan. -/
theorem komlos_plans (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ n, IsPPlan (cs n))
    (hf : ∀ n, M.PFeasI ν (cs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ cbar : ℝ → IState × Path → ℝ, IsPPlan cbar ∧
      ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cesaro (fun n => cs (φ n)) N q.1 q.2) atTop
        (𝓝 (cbar q.1 q.2)) := by
  obtain ⟨φ, g, hφ, -, hconv⟩ := komlos (M.lamW ν) (fun n q => cs n q.1 q.2)
    (fun n => (integrable_lamW htail hsupp (hc n) (hf n)).1)
    ⟨(A0 - M.abar) + M.Yb, fun n => (integrable_lamW htail hsupp (hc n) (hf n)).2⟩
  have h := hconv id strictMono_id
  have hcp : ∀ N, IsPPlan (cesaro (fun n => cs (φ n)) N) :=
    fun N => isPPlan_cesaro (fun n => hc (φ n)) N
  refine ⟨φ, hφ, fun σ p => max 0 (limsup (fun N => cesaro (fun n => cs (φ n)) N σ p) atTop),
    ⟨?_, fun σ p => le_max_left _ _, fun σ hσ x ω ω' hn hn' hs => ?_⟩, ?_⟩
  · exact measurable_const.max (Measurable.limsup fun N => (hcp N).meas)
  · show max 0 (limsup _ atTop) = max 0 (limsup _ atTop)
    congr 2; funext N; exact (hcp N).adapted σ hσ x ω ω' hn hn' hs
  · have h' : ∀ᵐ q ∂(M.lamW ν), Tendsto (fun N => cesaro (fun n => cs (φ n)) N q.1 q.2) atTop
        (𝓝 (g q)) := h
    filter_upwards [(M.pmeasI_ac_lamW ν).ae_le h'] with q hq
    have hlim : limsup (fun N => cesaro (fun n => cs (φ n)) N q.1 q.2) atTop = g q :=
      hq.limsup_eq
    have hg0 : 0 ≤ g q := ge_of_tendsto' hq fun N => (hcp N).nonneg _ _
    show Tendsto _ atTop (𝓝 (max 0 (limsup _ atTop)))
    rw [hlim, max_eq_right hg0]; exact hq

/-- **The limit of feasible plans is feasible**, by Fatou's lemma along each path. -/
theorem pfeasI_limit {ν : Measure IState} [IsProbabilityMeasure ν]
    {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ N, IsPPlan (cs N)) (hf : ∀ N, M.PFeasI ν (cs N))
    {cbar : ℝ → IState × Path → ℝ} (hcb : IsPPlan cbar)
    (hconv : ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cs N q.1 q.2) atTop (𝓝 (cbar q.1 q.2))) :
    M.PFeasI ν cbar := by
  have hp := ae_ae_swap hconv
  filter_upwards [hp, ae_all_iff.mpr hf] with p hpc hfp
  intro σ hσ
  have hE : Continuous fun τ => exp (-M.Dt 0 τ) := (M.continuous_Dt 0).neg.rexp
  have hEy := M.intervalIntegrable_ey_t 0 p.1.2 p.2 0 σ
  set Y := ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state p.1.2 τ p.2) with hY
  set B := p.1.1 + Y - exp (-M.Dt 0 σ) * M.abar with hB
  -- the bound on deflated consumption of each plan
  have hbound : ∀ N, ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cs N τ p ≤ B := by
    intro N
    obtain ⟨hI, hw⟩ := hfp N σ hσ
    have h := deflated_wealth_gen M.y (M.Dt 0) p.1.1 p.1.2 (sec (cs N) p.1) σ p.2
    have hEc : IntervalIntegrable (fun τ => exp (-M.Dt 0 τ) * cs N τ p) volume 0 σ :=
      hI.continuousOn_mul hE.continuousOn
    have hsplit : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) *
        (M.y (state p.1.2 τ p.2) - sec (cs N) p.1 τ p.2) =
        Y - ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cs N τ p := by
      rw [hY, ← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; unfold sec; ring
    rw [hsplit] at h
    have := mul_le_mul_of_nonneg_left hw (exp_pos (-M.Dt 0 σ)).le
    unfold pw at this
    rw [hB]; linarith
  -- Fatou on `(0, σ]`
  have hmN : ∀ N, Measurable fun τ => ENNReal.ofReal (exp (-M.Dt 0 τ) * cs N τ p) := fun N =>
    (hE.measurable.mul ((hc N).meas.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have hconvσ : ∀ᵐ τ ∂(volume.restrict (Ioc 0 σ)), Tendsto (fun N => cs N τ p) atTop
      (𝓝 (cbar τ p)) := ae_restrict_of_ae_restrict_of_subset (fun x hx => (le_of_lt hx.1 : (0:ℝ) ≤ x)) hpc
  have hlimf : ∀ᵐ τ ∂(volume.restrict (Ioc 0 σ)),
      liminf (fun N => ENNReal.ofReal (exp (-M.Dt 0 τ) * cs N τ p)) atTop =
        ENNReal.ofReal (exp (-M.Dt 0 τ) * cbar τ p) := by
    filter_upwards [hconvσ] with τ hτ
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hτ.const_mul _)).liminf_eq
  have hfat := lintegral_liminf_le (u := atTop) (μ := volume.restrict (Ioc 0 σ)) hmN
  rw [lintegral_congr_ae hlimf] at hfat
  have hle : ∫⁻ τ in Ioc 0 σ, ENNReal.ofReal (exp (-M.Dt 0 τ) * cbar τ p) ≤ ENNReal.ofReal B := by
    refine le_trans hfat (liminf_le_of_frequently_le' (Frequently.of_forall fun N => ?_))
    obtain ⟨hI, -⟩ := hfp N σ hσ
    have hI' : IntegrableOn (fun τ => exp (-M.Dt 0 τ) * cs N τ p) (Ioc 0 σ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mp (hI.continuousOn_mul hE.continuousOn)
    rw [← ofReal_integral_eq_lintegral_ofReal hI'
      (ae_of_all _ fun τ => mul_nonneg (exp_pos _).le ((hc N).nonneg τ p)),
      ← intervalIntegral.integral_of_le hσ]
    exact ENNReal.ofReal_le_ofReal (hbound N)
  -- integrability of the limit and the bound on its deflated consumption
  have hmb : Measurable fun τ => exp (-M.Dt 0 τ) * cbar τ p :=
    hE.measurable.mul (hcb.meas.comp (measurable_id.prodMk measurable_const))
  have hIb : IntegrableOn (fun τ => exp (-M.Dt 0 τ) * cbar τ p) (Ioc 0 σ) := by
    refine ⟨hmb.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have e : ∀ τ, ‖exp (-M.Dt 0 τ) * cbar τ p‖ₑ = ENNReal.ofReal (exp (-M.Dt 0 τ) * cbar τ p) :=
      fun τ => Real.eNorm_eq_ofReal (mul_nonneg (exp_pos _).le (hcb.nonneg τ p))
    simp only [e]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hIbI : IntervalIntegrable (fun τ => exp (-M.Dt 0 τ) * cbar τ p) volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mpr hIb
  have hintle : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cbar τ p ≤ B := by
    rw [intervalIntegral.integral_of_le hσ, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun τ => mul_nonneg (exp_pos _).le (hcb.nonneg τ p)) hmb.aestronglyMeasurable]
    have hB0 : 0 ≤ B := le_trans (intervalIntegral.integral_nonneg hσ fun τ _ =>
      mul_nonneg (exp_pos _).le ((hc 0).nonneg τ p)) (hbound 0)
    exact ENNReal.toReal_le_of_le_ofReal hB0 hle
  refine ⟨?_, ?_⟩
  · have hD : Continuous fun τ => exp (M.Dt 0 τ) := (M.continuous_Dt 0).rexp
    have := hIbI.continuousOn_mul hD.continuousOn
    refine this.congr ?_
    intro τ _
    simp only
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · have h := deflated_wealth_gen M.y (M.Dt 0) p.1.1 p.1.2 (sec cbar p.1) σ p.2
    have hsplit : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) *
        (M.y (state p.1.2 τ p.2) - sec cbar p.1 τ p.2) =
        Y - ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cbar τ p := by
      rw [hY, ← intervalIntegral.integral_sub hEy hIbI]; congr 1; funext τ; unfold sec; ring
    rw [hsplit] at h
    unfold pw
    have hpos := exp_pos (-M.Dt 0 σ)
    have key : exp (-M.Dt 0 σ) * M.abar ≤
        exp (-M.Dt 0 σ) * wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec cbar p.1) σ p.2 := by
      rw [h, hB] at *; linarith
    exact le_of_mul_le_mul_left key hpos

/-! ## The payoff of the limit -/

/-- Discounted consumption of a feasible plan is integrable, with a bound uniform over plans. -/
lemma discCons (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * c q.1 q.2) (M.pmeasI ν) ∧
      ∫ q, exp (-(M.ρ * q.1)) * c q.1 q.2 ∂(M.pmeasI ν) ≤
        exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) := by
  set C1 := exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) with hC1
  have hm : Measurable fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * c q.1 q.2 :=
    (measurable_fst.const_mul M.ρ).neg.exp.mul hc.meas
  have hsec : ∀ᵐ p ∂(M.popP ν), IntegrableOn (fun σ => exp (-(M.ρ * σ)) * c σ p) (Ici 0) ∧
      ∫ σ in Ici 0, exp (-(M.ρ * σ)) * c σ p ≤ C1 := by
    filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hfp hA
    obtain ⟨h1, h2⟩ := M.consRho_bound htail (hc.isPlan_sec p.1) (a := p.1.1) (j := p.1.2)
      (ω := p.2) hfp
    refine ⟨h1, le_trans h2 ?_⟩
    exact mul_le_mul_of_nonneg_left (by linarith [hA.2]) (exp_pos _).le
  have hint : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * c q.1 q.2)
      (M.pmeasI ν) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨hsec.mono fun p hp => hp.1, ?_⟩
    refine (integrable_const |C1|).mono'
      (hm.norm.stronglyMeasurable.integral_prod_left'
        (μ := volume.restrict (Ici (0:ℝ)))).aestronglyMeasurable ?_
    filter_upwards [hsec] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∫ σ in Ici 0, ‖exp (-(M.ρ * σ)) * c σ p‖ = ∫ σ in Ici 0, exp (-(M.ρ * σ)) * c σ p :=
      integral_congr_ae (ae_of_all _ fun σ => by
        show ‖exp (-(M.ρ * σ)) * c σ p‖ = exp (-(M.ρ * σ)) * c σ p
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hc.nonneg σ p))])
    rw [e]; exact le_trans hp.2 (le_abs_self _)
  refine ⟨hint, ?_⟩
  rw [pmeasI, integral_prod_symm _ hint]
  have h1 := integral_mono_ae hint.integral_prod_right (integrable_const (μ := M.popP ν) C1)
    (hsec.mono fun p hp => hp.2)
  rwa [integral_const, probReal_univ, one_smul] at h1

lemma integral_exp_pmeasI {ν : Measure IState} [IsProbabilityMeasure ν] :
    ∫ q : ℝ × (IState × Path), exp (-(M.ρ * q.1)) ∂(M.pmeasI ν) = 1 / M.ρ := by
  rw [pmeasI, integral_fun_fst (fun σ => exp (-(M.ρ * σ))), probReal_univ, one_smul,
    integral_Ici_exp_neg M.hρ]

lemma integrable_exp_pmeasI {ν : Measure IState} [IsProbabilityMeasure ν] :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1))) (M.pmeasI ν) :=
  (integrableOn_Ici_exp_neg M.hρ).comp_fst (M.popP ν)

set_option maxHeartbeats 2000000 in
/-- **Upper semicontinuity of the payoff.** If feasible plans with payoffs at least `S - δ_N`,
`δ_N → 0`, converge almost everywhere to a feasible plan, its payoff is at least `S`. The proof
applies Fatou's lemma to `e^{-ρσ}(H̃(λ) + λ c - u(c)) ≥ 0` and lets `λ → 0`. -/
theorem JI_limit (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ N, IsPPlan (cs N))
    (hf : ∀ N, M.PFeasI ν (cs N)) (hb : ∀ N, M.JI ν (cs N) ≠ ⊥) {S : ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hS : ∀ N, S - δ N ≤ (M.JI ν (cs N)).toReal)
    {cbar : ℝ → IState × Path → ℝ} (hcb : IsPPlan cbar) (hfb : M.PFeasI ν cbar)
    (hconv : ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cs N q.1 q.2) atTop (𝓝 (cbar q.1 q.2))) :
    M.JI ν cbar ≠ ⊥ ∧ S ≤ (M.JI ν cbar).toReal := by
  set C1 := exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) with hC1
  have hd : ∀ N, M.PPos (M.pmeasI ν) (cs N) ∧ Integrable (M.prun (cs N)) (M.pmeasI ν) :=
    fun N => M.JI_ne_bot (hb N)
  have hposall : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → ∀ N, 0 < cs N q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · have : ∀ᵐ q ∂(M.pmeasI ν), ∀ N, 0 < cs N q.1 q.2 := ae_all_iff.mpr fun N => (hd N).1 hγ
      filter_upwards [this] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  have hq0 : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 := by
    rw [ae_iff]
    have e : {q : ℝ × (IState × Path) | ¬0 ≤ q.1} = {σ : ℝ | ¬0 ≤ σ} ×ˢ univ := by
      ext q; simp
    rw [e, pmeasI, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ici]
    have : {σ : ℝ | ¬0 ≤ σ} ∩ Ici 0 = ∅ := by ext σ; simp
    rw [this, measure_empty, zero_mul]
  -- the estimate for a fixed dual parameter `λ`
  have key : ∀ lam : ℝ, 0 < lam →
      M.JI ν cbar ≠ ⊥ ∧ S - lam * C1 ≤ (M.JI ν cbar).toReal := by
    intro lam hlam
    set H := hstar M.γ lam with hH
    set K := H / M.ρ + lam * C1 - S with hK
    -- the nonnegative integrands
    obtain ⟨hN, hNdef⟩ : ∃ hN : ℕ → ℝ × (IState × Path) → ℝ, hN = fun N q =>
        exp (-(M.ρ * q.1)) * (H + lam * cs N q.1 q.2 - util M.γ (cs N q.1 q.2)) := ⟨_, rfl⟩
    obtain ⟨hL, hLdef⟩ : ∃ hL : ℝ × (IState × Path) → ℝ, hL = fun q =>
        exp (-(M.ρ * q.1)) * (H + lam * cbar q.1 q.2 - util M.γ (cbar q.1 q.2)) := ⟨_, rfl⟩
    have hNsplit : ∀ N q, hN N q = H * exp (-(M.ρ * q.1)) +
        lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2) - M.prun (cs N) q := by
      intro N q; rw [hNdef]; unfold prun; ring
    have hLsplit : ∀ q, M.prun cbar q = H * exp (-(M.ρ * q.1)) +
        lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2) - hL q := by
      intro q; rw [hLdef]; unfold prun; ring
    have hNint : ∀ N, Integrable (hN N) (M.pmeasI ν) := by
      intro N
      have e : hN N = fun q => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2) - M.prun (cs N) q := funext (hNsplit N)
      rw [e]
      exact ((M.integrable_exp_pmeasI.const_mul H).add
        ((M.discCons htail hsupp (hc N) (hf N)).1.const_mul lam)).sub (hd N).2
    have hN0 : ∀ N, ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ hN N q := by
      intro N
      filter_upwards [hposall] with q hq
      rw [hNdef]
      have := util_sub_le_hstar M.hγ hlam ((hc N).nonneg q.1 q.2) (fun h => hq h N)
      exact mul_nonneg (exp_pos _).le (by rw [hH]; linarith)
    have hNval : ∀ N, ∫ q, hN N q ∂(M.pmeasI ν) ≤ K + δ N := by
      intro N
      have hA1 : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)))
          (M.pmeasI ν) := M.integrable_exp_pmeasI.const_mul H
      have hA2 : Integrable (fun q : ℝ × (IState × Path) =>
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2)) (M.pmeasI ν) :=
        (M.discCons htail hsupp (hc N) (hf N)).1.const_mul lam
      have hA : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2)) (M.pmeasI ν) := hA1.add hA2
      rw [integral_congr_ae (ae_of_all _ fun q => hNsplit N q), integral_sub hA (hd N).2,
        integral_add hA1 hA2, integral_const_mul, integral_const_mul, M.integral_exp_pmeasI]
      have h1 := (M.discCons htail hsupp (hc N) (hf N)).2
      have h2 := hS N
      rw [M.JI_eq (hd N).1 (hd N).2, EReal.toReal_coe] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
      rw [hK]
      have : H * (1 / M.ρ) = H / M.ρ := by ring
      linarith
    have hK0 : 0 ≤ K := by
      have h1 : ∀ N, -δ N ≤ K := fun N => by
        have := integral_nonneg_of_ae (hN0 N); linarith [hNval N]
      have h2 : Tendsto (fun N => -δ N) atTop (𝓝 0) := by simpa using hδ.neg
      exact le_of_tendsto' h2 h1
    -- Fatou
    have hGm : ∀ N, Measurable fun q => ENNReal.ofReal (hN N q) := by
      intro N
      have e : hN N = fun q => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2) - M.prun (cs N) q := funext (hNsplit N)
      rw [e]
      exact (((measurable_fst.const_mul M.ρ).neg.exp.const_mul H).add
        (((measurable_fst.const_mul M.ρ).neg.exp.mul (hc N).meas).const_mul lam)).sub
          (M.measurable_prun (hc N).meas) |>.ennreal_ofReal
    have hfat := lintegral_liminf_le (u := atTop) (μ := M.pmeasI ν) hGm
    have hrhs : liminf (fun N => ∫⁻ q, ENNReal.ofReal (hN N q) ∂(M.pmeasI ν)) atTop ≤
        ENNReal.ofReal K := by
      have e : ∀ N, ∫⁻ q, ENNReal.ofReal (hN N q) ∂(M.pmeasI ν) =
          ENNReal.ofReal (∫ q, hN N q ∂(M.pmeasI ν)) := fun N =>
        (ofReal_integral_eq_lintegral_ofReal (hNint N) (hN0 N)).symm
      simp only [e]
      have hlim : Tendsto (fun N => ENNReal.ofReal (K + δ N)) atTop (𝓝 (ENNReal.ofReal K)) := by
        have h0 := (ENNReal.continuous_ofReal.tendsto (K + 0)).comp (hδ.const_add K)
        rw [add_zero] at h0
        exact h0
      calc liminf (fun N => ENNReal.ofReal (∫ q, hN N q ∂(M.pmeasI ν))) atTop
          ≤ liminf (fun N => ENNReal.ofReal (K + δ N)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun N => ENNReal.ofReal_le_ofReal (hNval N))
        _ = ENNReal.ofReal K := hlim.liminf_eq
    -- the pointwise limit
    have hpt : ∀ᵐ q ∂(M.pmeasI ν),
        liminf (fun N => ENNReal.ofReal (hN N q)) atTop =
          if 1 ≤ M.γ ∧ cbar q.1 q.2 = 0 then ⊤ else ENNReal.ofReal (hL q) := by
      filter_upwards [hconv, hposall] with q hq hpq
      split_ifs with hcase
      · -- `u(c) → -∞`
        obtain ⟨hγ, hz⟩ := hcase
        have hw : Tendsto (fun N => cs N q.1 q.2) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hz ▸ hq, Eventually.of_forall fun N => hpq hγ N⟩
        have hu := (tendsto_util_atBot hγ).comp hw
        have h1 : Tendsto (fun N => H + lam * cs N q.1 q.2 - util M.γ (cs N q.1 q.2)) atTop
            atTop := by
          have h2 : Tendsto (fun N => H + lam * cs N q.1 q.2) atTop (𝓝 (H + lam * 0)) := by
            rw [← hz]; exact (hq.const_mul lam).const_add H
          have h3 : Tendsto (fun N => -util M.γ (cs N q.1 q.2)) atTop atTop :=
            tendsto_neg_atBot_atTop.comp hu
          simpa [sub_eq_add_neg] using h2.add_atTop h3
        have h4 : Tendsto (fun N => hN N q) atTop atTop := by
          rw [hNdef]; exact h1.const_mul_atTop (exp_pos _)
        exact ((ENNReal.tendsto_ofReal_atTop).comp h4).liminf_eq
      · have hc' : ContinuousAt (util M.γ) (cbar q.1 q.2) := by
          by_cases hγ : 1 ≤ M.γ
          · have hpos : 0 < cbar q.1 q.2 := lt_of_le_of_ne (hcb.nonneg _ _)
              (fun h => hcase ⟨hγ, h.symm⟩)
            exact util_continuousAt hpos
          · push Not at hγ
            exact (util_continuous_of_lt_one hγ).continuousAt
        have h1 : Tendsto (fun N => hN N q) atTop (𝓝 (hL q)) := by
          rw [hNdef, hLdef]
          exact (((hq.const_mul lam).const_add H).sub (hc'.tendsto.comp hq)).const_mul _
        exact ((ENNReal.continuous_ofReal.tendsto _).comp h1).liminf_eq
    -- positivity of the limit plan
    have hmL : Measurable fun q => liminf (fun N => ENNReal.ofReal (hN N q)) atTop :=
      Measurable.liminf hGm
    have hlt : ∫⁻ q, liminf (fun N => ENNReal.ofReal (hN N q)) atTop ∂(M.pmeasI ν) < ⊤ :=
      lt_of_le_of_lt (le_trans hfat hrhs) ENNReal.ofReal_lt_top
    have hposb : M.PPos (M.pmeasI ν) cbar := by
      intro hγ
      have hZ : (M.pmeasI ν) {q | cbar q.1 q.2 = 0} = 0 := by
        by_contra hZ
        have htop : ∫⁻ q, liminf (fun N => ENNReal.ofReal (hN N q)) atTop ∂(M.pmeasI ν) = ⊤ := by
          refine lintegral_eq_top_of_measure_eq_top_ne_zero hmL.aemeasurable ?_
          intro h0
          apply hZ
          refine measure_mono_null_ae ?_ h0
          filter_upwards [hpt] with q hq hz
          show liminf (fun N => ENNReal.ofReal (hN N q)) atTop = ⊤
          rw [hq, ite_eq_left ⟨hγ, hz⟩]
        exact absurd htop (ne_of_lt hlt)
      have : ∀ᵐ q ∂(M.pmeasI ν), cbar q.1 q.2 ≠ 0 := by
        rw [ae_iff]; simpa using hZ
      filter_upwards [this] with q hq
      exact lt_of_le_of_ne (hcb.nonneg _ _) (Ne.symm hq)
    -- the integrable bound
    have hpt' : ∀ᵐ q ∂(M.pmeasI ν),
        liminf (fun N => ENNReal.ofReal (hN N q)) atTop = ENNReal.ofReal (hL q) := by
      have hpos' : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < cbar q.1 q.2 := by
        by_cases hγ : 1 ≤ M.γ
        · filter_upwards [hposb hγ] with q hq using fun _ => hq
        · exact ae_of_all _ fun q h => absurd h hγ
      filter_upwards [hpt, hpos'] with q hq hp
      rw [hq]
      split_ifs with hcase
      · exact absurd hcase.2 (ne_of_gt (hp hcase.1))
      · rfl
    have hL0 : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ hL q := by
      have hpos' : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < cbar q.1 q.2 := by
        by_cases hγ : 1 ≤ M.γ
        · filter_upwards [hposb hγ] with q hq using fun _ => hq
        · exact ae_of_all _ fun q h => absurd h hγ
      filter_upwards [hpos'] with q hq
      rw [hLdef]
      have := util_sub_le_hstar M.hγ hlam (hcb.nonneg q.1 q.2) hq
      exact mul_nonneg (exp_pos _).le (by rw [hH]; linarith)
    have hLm : Measurable hL := by
      rw [hLdef]
      exact (measurable_fst.const_mul M.ρ).neg.exp.mul ((measurable_const.add
        (hcb.meas.const_mul lam)).sub ((measurable_util M.γ).comp hcb.meas))
    have hLlin : ∫⁻ q, ENNReal.ofReal (hL q) ∂(M.pmeasI ν) ≤ ENNReal.ofReal K := by
      rw [← lintegral_congr_ae hpt']; exact le_trans hfat hrhs
    have hLint : Integrable hL (M.pmeasI ν) := by
      refine ⟨hLm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have e : ∫⁻ q, ‖hL q‖ₑ ∂(M.pmeasI ν) = ∫⁻ q, ENNReal.ofReal (hL q) ∂(M.pmeasI ν) :=
        lintegral_congr_ae (hL0.mono fun q hq => Real.eNorm_eq_ofReal hq)
      rw [e]; exact lt_of_le_of_lt hLlin ENNReal.ofReal_lt_top
    have hLle : ∫ q, hL q ∂(M.pmeasI ν) ≤ K := by
      rw [integral_eq_lintegral_of_nonneg_ae hL0 hLm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hK0 hLlin
    -- the payoff of the limit plan
    obtain ⟨hcbI, hcbB⟩ := M.discCons htail hsupp hcb hfb
    have hrunI : Integrable (M.prun cbar) (M.pmeasI ν) := by
      have e : M.prun cbar = fun q => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2) - hL q := funext hLsplit
      rw [e]
      exact ((M.integrable_exp_pmeasI.const_mul H).add (hcbI.const_mul lam)).sub hLint
    rw [M.JI_eq hposb hrunI, EReal.toReal_coe]
    refine ⟨EReal.coe_ne_bot _, ?_⟩
    have hB1 : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)))
        (M.pmeasI ν) := M.integrable_exp_pmeasI.const_mul H
    have hB2 : Integrable (fun q : ℝ × (IState × Path) =>
        lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2)) (M.pmeasI ν) := hcbI.const_mul lam
    have hB : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)) +
        lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2)) (M.pmeasI ν) := hB1.add hB2
    rw [integral_congr_ae (ae_of_all _ fun q => hLsplit q), integral_sub hB hLint,
      integral_add hB1 hB2, integral_const_mul, integral_const_mul, M.integral_exp_pmeasI]
    have h1 : 0 ≤ ∫ q, exp (-(M.ρ * q.1)) * cbar q.1 q.2 ∂(M.pmeasI ν) :=
      integral_nonneg fun q => mul_nonneg (exp_pos _).le (hcb.nonneg _ _)
    have h2 := mul_nonneg hlam.le h1
    rw [hK] at hLle
    have : H * (1 / M.ρ) = H / M.ρ := by ring
    linarith
  -- letting `λ → 0`
  have hb1 : M.JI ν cbar ≠ ⊥ := (key 1 one_pos).1
  refine ⟨hb1, le_of_forall_pos_lt_add fun ε hε => ?_⟩
  have hl : 0 < ε / (|C1| + 1) := by positivity
  have h := (key _ hl).2
  have h3 : ε / (|C1| + 1) * C1 < ε := by
    have h4 : ε / (|C1| + 1) * C1 ≤ ε / (|C1| + 1) * |C1| :=
      mul_le_mul_of_nonneg_left (le_abs_self C1) hl.le
    have h5 : ε / (|C1| + 1) * |C1| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C1]
    linarith
  linarith

/-! ## Existence and uniqueness -/

lemma VI_ne_top (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) : M.VI ν ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top (M.JIbound A0))
    (iSup₂_le fun _ ⟨hc, hf⟩ => M.JI_le htail hsupp hc hf)

lemma VI_ne_bot {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0) :
    M.VI ν ≠ ⊥ :=
  ne_bot_of_le_ne_bot M.pdisp_JI (M.JI_le_VI M.isPPlan_pdisp (M.pdisp_feas hsupp))

/-- **Lemma 19 (ii), existence.** The problem on `[0, ∞)` has an optimal plan, and its value is
finite. -/
theorem exists_optI (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) :
    ∃ c, IsPPlan c ∧ M.PFeasI ν c ∧ M.JI ν c ≠ ⊥ ∧ M.JI ν c = M.VI ν := by
  have hVtop := M.VI_ne_top htail hsupp
  have hVbot := M.VI_ne_bot hsupp
  obtain ⟨S, hSdef⟩ : ∃ S, S = (M.VI ν).toReal := ⟨_, rfl⟩
  have hseq : ∀ n : ℕ, ∃ c, IsPPlan c ∧ M.PFeasI ν c ∧ M.JI ν c ≠ ⊥ ∧
      S - 1 / ((n : ℝ) + 1) < (M.JI ν c).toReal := by
    intro n
    have hpos : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : ((S - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < M.VI ν := by
      rw [← EReal.coe_toReal hVtop hVbot, ← hSdef]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    unfold VI at hlt
    rw [lt_iSup_iff] at hlt
    obtain ⟨c, hc'⟩ := hlt
    rw [lt_iSup_iff] at hc'
    obtain ⟨⟨hP, hF⟩, hO⟩ := hc'
    have hb : M.JI ν c ≠ ⊥ := ne_bot_of_gt hO
    have ht : M.JI ν c ≠ ⊤ := ne_top_of_le_ne_top hVtop (M.JI_le_VI hP hF)
    refine ⟨c, hP, hF, hb, ?_⟩
    rw [← EReal.coe_toReal ht hb] at hO
    exact EReal.coe_lt_coe_iff.mp hO
  choose cs hcP hcF hcB hcV using hseq
  obtain ⟨φ, hφ, cbar, hcb, hconv⟩ := M.komlos_plans htail hsupp hcP hcF
  have hĉP : ∀ N, IsPPlan (cesaro (fun n => cs (φ n)) N) :=
    fun N => isPPlan_cesaro (fun n => hcP (φ n)) N
  have hĉF : ∀ N, M.PFeasI ν (cesaro (fun n => cs (φ n)) N) :=
    fun N => M.pfeasI_cesaro (fun n => hcF (φ n)) N
  have hĉJ := fun N => M.JI_cesaro (ν := ν) (fun n => hcP (φ n)) (fun n => hcB (φ n)) N
  obtain ⟨u, hudef⟩ : ∃ u : ℕ → ℝ, u = fun n => 1 / ((φ n : ℝ) + 1) := ⟨_, rfl⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [hudef]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, δ = fun N => (∑ n ∈ Finset.range (N + 1), u n) / (N + 1) :=
    ⟨_, rfl⟩
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := hu.cesaro.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    rw [hδdef]
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    rw [div_eq_inv_mul]
  have hS : ∀ N, S - δ N ≤ (M.JI ν (cesaro (fun n => cs (φ n)) N)).toReal := by
    intro N
    have h1 := (hĉJ N).2
    have h2 : ∑ n ∈ Finset.range (N + 1), (S - u n) ≤
        ∑ n ∈ Finset.range (N + 1), (M.JI ν (cs (φ n))).toReal :=
      Finset.sum_le_sum fun n _ => by rw [hudef]; exact (hcV (φ n)).le
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    rw [hδdef]
    have hN : (0:ℝ) < N + 1 := by positivity
    have h3 : S - (∑ n ∈ Finset.range (N + 1), u n) / (N + 1) ≤
        (∑ n ∈ Finset.range (N + 1), (M.JI ν (cs (φ n))).toReal) / (N + 1) := by
      rw [le_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne']
      push_cast at h2
      linarith
    exact le_trans h3 h1
  have hfb := M.pfeasI_limit hĉP hĉF hcb hconv
  obtain ⟨hJb, hJS⟩ := M.JI_limit htail hsupp hĉP hĉF (fun N => (hĉJ N).1) hδ hS hcb hfb hconv
  refine ⟨cbar, hcb, hfb, hJb, le_antisymm (M.JI_le_VI hcb hfb) ?_⟩
  have ht : M.JI ν cbar ≠ ⊤ := ne_top_of_le_ne_top hVtop (M.JI_le_VI hcb hfb)
  rw [← EReal.coe_toReal hVtop hVbot, ← EReal.coe_toReal ht hJb, ← hSdef]
  exact EReal.coe_le_coe_iff.mpr hJS

/-- **Lemma 19 (ii), uniqueness.** Two optimal plans agree almost everywhere. -/
theorem optI_unique {ν : Measure IState} [IsProbabilityMeasure ν]
    {c₁ c₂ : ℝ → IState × Path → ℝ} (h1 : IsPPlan c₁) (h2 : IsPPlan c₂) (hf1 : M.PFeasI ν c₁)
    (hf2 : M.PFeasI ν c₂) (hb1 : M.JI ν c₁ ≠ ⊥) (hJ1 : M.JI ν c₁ = M.VI ν)
    (hJ2 : M.JI ν c₂ = M.VI ν) (hVtop : M.VI ν ≠ ⊤) :
    ∀ᵐ q ∂(M.pmeasI ν), c₁ q.1 q.2 = c₂ q.1 q.2 := by
  have hb2 : M.JI ν c₂ ≠ ⊥ := by rw [hJ2, ← hJ1]; exact hb1
  obtain ⟨cs, hcs⟩ : ∃ cs : ℕ → ℝ → IState × Path → ℝ, cs = fun n => if n = 0 then c₁ else c₂ :=
    ⟨_, rfl⟩
  have hcsP : ∀ n, IsPPlan (cs n) := fun n => by
    rw [hcs]; dsimp only; split_ifs; exacts [h1, h2]
  have hcsF : ∀ n, M.PFeasI ν (cs n) := fun n => by
    rw [hcs]; dsimp only; split_ifs; exacts [hf1, hf2]
  have hcsB : ∀ n, M.JI ν (cs n) ≠ ⊥ := fun n => by
    rw [hcs]; dsimp only; split_ifs; exacts [hb1, hb2]
  obtain ⟨hmb, hmle⟩ := M.JI_cesaro hcsP hcsB 1
  have hmP := isPPlan_cesaro hcsP 1
  have hmF := M.pfeasI_cesaro hcsF 1
  have hcs0 : cs 0 = c₁ := by rw [hcs]; simp
  have hcs1 : cs 1 = c₂ := by rw [hcs]; simp
  -- the average is optimal too
  have hmV : M.JI ν (cesaro cs 1) ≤ M.VI ν := M.JI_le_VI hmP hmF
  have hVb : M.VI ν ≠ ⊥ := by rw [← hJ1]; exact hb1
  have hsum : (∑ n ∈ Finset.range (1 + 1), (M.JI ν (cs n)).toReal) / (((1:ℕ):ℝ) + 1) =
      (M.VI ν).toReal := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hcs0, hcs1, hJ1, hJ2]; push_cast; ring
  rw [hsum] at hmle
  have hmt : M.JI ν (cesaro cs 1) ≠ ⊤ := ne_top_of_le_ne_top hVtop hmV
  have hmeq : (M.JI ν (cesaro cs 1)).toReal = (M.VI ν).toReal :=
    le_antisymm (EReal.toReal_le_toReal hmV hmb hVtop) (by exact_mod_cast hmle)
  -- the concavity gap has integral zero
  obtain ⟨hp1, hi1⟩ := M.JI_ne_bot hb1
  obtain ⟨hp2, hi2⟩ := M.JI_ne_bot hb2
  obtain ⟨hpm, him⟩ := M.JI_ne_bot hmb
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ × (IState × Path) → ℝ, g = fun q =>
      M.prun (cesaro cs 1) q - (M.prun c₁ q + M.prun c₂ q) / 2 := ⟨_, rfl⟩
  have hgi : Integrable g (M.pmeasI ν) := by
    rw [hgdef]; exact him.sub ((hi1.add hi2).div_const 2)
  have hpos12 : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < c₁ q.1 q.2 ∧ 0 < c₂ q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hp1 hγ, hp2 hγ] with q hq1 hq2 using fun _ => ⟨hq1, hq2⟩
    · exact ae_of_all _ fun q h => absurd h hγ
  have hmid : ∀ q : ℝ × (IState × Path),
      cesaro cs 1 q.1 q.2 = (c₁ q.1 q.2 + c₂ q.1 q.2) / 2 := by
    intro q
    unfold cesaro
    rw [Finset.sum_range_succ, Finset.sum_range_one, hcs0, hcs1]
    norm_num
  have hg0 : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ g q := by
    filter_upwards [hpos12] with q hq
    rw [hgdef]
    simp only [prun]
    rw [hmid]
    have := util_avg (s := Finset.range 2) M.hγ ⟨0, by simp⟩
      (c := fun n => if n = 0 then c₁ q.1 q.2 else c₂ q.1 q.2)
      (fun n _ => by split_ifs; exacts [h1.nonneg _ _, h2.nonneg _ _])
      (fun hγ n _ => by split_ifs; exacts [(hq hγ).1, (hq hγ).2])
    simp only [Finset.sum_range_succ, Finset.card_range] at this
    norm_num at this
    have he := exp_pos (-(M.ρ * q.1))
    have : exp (-(M.ρ * q.1)) * ((util M.γ (c₁ q.1 q.2) + util M.γ (c₂ q.1 q.2)) / 2) ≤
        exp (-(M.ρ * q.1)) * util M.γ ((c₁ q.1 q.2 + c₂ q.1 q.2) / 2) :=
      mul_le_mul_of_nonneg_left this he.le
    linarith
  have hgint : ∫ q, g q ∂(M.pmeasI ν) = 0 := by
    have hA : Integrable (fun q => (M.prun c₁ q + M.prun c₂ q) / 2) (M.pmeasI ν) :=
      (hi1.add hi2).div_const 2
    have e : ∫ q, g q ∂(M.pmeasI ν) = ∫ q, M.prun (cesaro cs 1) q ∂(M.pmeasI ν) -
        ∫ q, (M.prun c₁ q + M.prun c₂ q) / 2 ∂(M.pmeasI ν) := by
      rw [hgdef]; exact integral_sub him hA
    rw [e, integral_div, integral_add hi1 hi2]
    have e1 : (M.JI ν c₁).toReal = ∫ q, M.prun c₁ q ∂(M.pmeasI ν) := by
      rw [M.JI_eq hp1 hi1, EReal.toReal_coe]
    have e2 : (M.JI ν c₂).toReal = ∫ q, M.prun c₂ q ∂(M.pmeasI ν) := by
      rw [M.JI_eq hp2 hi2, EReal.toReal_coe]
    have em : (M.JI ν (cesaro cs 1)).toReal = ∫ q, M.prun (cesaro cs 1) q ∂(M.pmeasI ν) := by
      rw [M.JI_eq hpm him, EReal.toReal_coe]
    rw [← e1, ← e2, ← em, hmeq, hJ1, hJ2]; ring
  have hgz := (integral_eq_zero_iff_of_nonneg_ae hg0 hgi).mp hgint
  filter_upwards [hgz, hpos12] with q hq hpq
  by_contra hne
  have hlt := util_mid_lt M.hγ (h1.nonneg q.1 q.2) (h2.nonneg q.1 q.2) hpq hne
  have : g q = 0 := hq
  rw [hgdef] at this
  simp only [prun] at this
  rw [hmid] at this
  have he := exp_pos (-(M.ρ * q.1))
  have := mul_lt_mul_of_pos_left hlt he
  nlinarith

/-! ## Lemma 19 (i): bounds -/

/-- Feasibility on `[0, T]` for the population, as in Section 2. -/
def PFeas (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : Prop :=
  ∀ᵐ p ∂(M.popP ν), IntervalIntegrable (fun s => c s p) volume 0 M.T ∧
    ∀ σ ∈ Icc 0 M.T, M.abar ≤ M.pw c σ p

/-- **Lemma 19 (i), along a path.** With nonnegative consumption from initial wealth at most `A₀`,
wealth on `[0, T]` is at most `Ā = e^{r̂T}(A₀ + y₂ T)`; if wealth at `T` is above the limit,
consumption deflated to date zero is at most `K₀ = A₀ + e^{r̂T}(y₂ T + |a̲|)`. -/
theorem lemma19_i_path {a A0 : ℝ} (hA0 : 0 ≤ A0) (ha : a ≤ A0) {j : Bool}
    {c : ℝ → Path → ℝ} {ω : Path} (hc0 : ∀ σ, 0 ≤ c σ ω)
    (hI : IntervalIntegrable (fun s => c s ω) volume 0 M.T) :
    (∀ σ ∈ Icc 0 M.T, wealth M.y (M.Dt 0) a j c σ ω ≤
      exp (M.rhat * M.T) * (A0 + M.y true * M.T)) ∧
    (M.abar ≤ wealth M.y (M.Dt 0) a j c M.T ω →
      ∫ τ in (0:ℝ)..M.T, exp (-M.Dt 0 τ) * c τ ω ≤
        A0 + exp (M.rhat * M.T) * (M.y true * M.T + (-M.abar))) := by
  have hT := M.hT.le
  have hE : Continuous fun τ => exp (-M.Dt 0 τ) := (M.continuous_Dt 0).neg.rexp
  have hnegD : ∀ τ ∈ Icc 0 M.T, exp (-M.Dt 0 τ) ≤ exp (M.rhat * M.T) := fun τ hτ =>
    M.Dt_neg_le 0 (by simpa using hτ) ⟨le_rfl, hT⟩
  have hposD : ∀ τ ∈ Icc 0 M.T, exp (M.Dt 0 τ) ≤ exp (M.rhat * M.T) := fun τ hτ =>
    M.Dt_le 0 (by simpa using hτ) ⟨le_rfl, hT⟩
  have hsplit : ∀ σ ∈ Icc 0 M.T, ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * (M.y (state j τ ω) - c τ ω) =
      (∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state j τ ω)) -
        ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * c τ ω := by
    intro σ hσ
    have hIσ : IntervalIntegrable (fun s => c s ω) volume 0 σ := hI.mono_set (by
      rw [uIcc_of_le hσ.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hσ.2)
    rw [← intervalIntegral.integral_sub (M.intervalIntegrable_ey_t 0 j ω 0 σ)
      (hIσ.continuousOn_mul hE.continuousOn)]
    congr 1; funext τ; ring
  have hY : ∀ σ ∈ Icc 0 M.T, ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state j τ ω) ≤
      exp (M.rhat * M.T) * (M.y true * M.T) := by
    intro σ hσ
    have h1 := intervalIntegral.integral_mono_on hσ.1 (M.intervalIntegrable_ey_t 0 j ω 0 σ)
      (intervalIntegrable_const (c := exp (M.rhat * M.T) * M.y true))
      (fun τ hτ => mul_le_mul (hnegD τ ⟨hτ.1, le_trans hτ.2 hσ.2⟩) (M.y_le _) (M.y_nonneg _)
        (exp_pos _).le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    have := mul_le_mul_of_nonneg_left hσ.2 (mul_nonneg (exp_pos (M.rhat * M.T)).le (M.y_nonneg true))
    nlinarith
  have hC0 : ∀ σ ∈ Icc 0 M.T, 0 ≤ ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * c τ ω := fun σ hσ =>
    intervalIntegral.integral_nonneg hσ.1 fun τ _ => mul_nonneg (exp_pos _).le (hc0 τ)
  refine ⟨fun σ hσ => ?_, fun hw => ?_⟩
  · have h := deflated_wealth_gen M.y (M.Dt 0) a j c σ ω
    rw [hsplit σ hσ] at h
    have hC' := hC0 σ hσ
    have hw : wealth M.y (M.Dt 0) a j c σ ω =
        exp (M.Dt 0 σ) * (exp (-M.Dt 0 σ) * wealth M.y (M.Dt 0) a j c σ ω) := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rw [hw, h]
    have hDpos := exp_pos (M.Dt 0 σ)
    -- the initial wealth term
    have h1 : exp (M.Dt 0 σ) * a ≤ exp (M.rhat * M.T) * A0 := by
      rcases le_total 0 a with ha0 | ha0
      · exact mul_le_mul (hposD σ hσ) ha (by exact ha0) (exp_pos _).le
      · have : exp (M.Dt 0 σ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hDpos.le ha0
        have : 0 ≤ exp (M.rhat * M.T) * A0 := mul_nonneg (exp_pos _).le hA0
        linarith
    -- the income term, with the growth factor `e^{R(σ) - R(τ)} ≤ e^{r̂ T}`
    have h2 : exp (M.Dt 0 σ) * ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state j τ ω) ≤
        exp (M.rhat * M.T) * (M.y true * M.T) := by
      rw [← intervalIntegral.integral_const_mul]
      have hb : ∀ τ ∈ Icc 0 σ, exp (M.Dt 0 σ) * (exp (-M.Dt 0 τ) * M.y (state j τ ω)) ≤
          exp (M.rhat * M.T) * M.y true := by
        intro τ hτ
        rw [← mul_assoc, ← exp_add]
        refine mul_le_mul (exp_le_exp.mpr ?_) (M.y_le _) (M.y_nonneg _) (exp_pos _).le
        have := M.R_lip σ τ
        rw [abs_of_nonneg (by linarith [hτ.2] : 0 ≤ σ - τ)] at this
        simp only [Dt, zero_add, M.R_zero, sub_zero]
        have := le_abs_self (M.R σ - M.R τ)
        have : M.rhat * (σ - τ) ≤ M.rhat * M.T :=
          mul_le_mul_of_nonneg_left (by linarith [hτ.1, hσ.2]) M.rhat_nonneg
        linarith
      have hI1 : IntervalIntegrable (fun τ => exp (M.Dt 0 σ) *
          (exp (-M.Dt 0 τ) * M.y (state j τ ω))) volume 0 σ :=
        (M.intervalIntegrable_ey_t 0 j ω 0 σ).const_mul _
      have := intervalIntegral.integral_mono_on hσ.1 hI1
        (intervalIntegrable_const (c := exp (M.rhat * M.T) * M.y true)) hb
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
      have h3 : σ * (exp (M.rhat * M.T) * M.y true) ≤ M.T * (exp (M.rhat * M.T) * M.y true) :=
        mul_le_mul_of_nonneg_right hσ.2 (mul_nonneg (exp_pos _).le (M.y_nonneg true))
      nlinarith
    have h4 : 0 ≤ exp (M.Dt 0 σ) * ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * c τ ω :=
      mul_nonneg hDpos.le hC'
    nlinarith
  · have h := deflated_wealth_gen M.y (M.Dt 0) a j c M.T ω
    rw [hsplit M.T ⟨hT, le_rfl⟩] at h
    have hY' := hY M.T ⟨hT, le_rfl⟩
    have hlim : exp (-M.Dt 0 M.T) * M.abar ≤
        exp (-M.Dt 0 M.T) * wealth M.y (M.Dt 0) a j c M.T ω :=
      mul_le_mul_of_nonneg_left hw (exp_pos _).le
    have hab : exp (-M.Dt 0 M.T) * (-M.abar) ≤ exp (M.rhat * M.T) * (-M.abar) :=
      mul_le_mul_of_nonneg_right (hnegD M.T ⟨hT, le_rfl⟩) (by linarith [M.habar])
    nlinarith

end Model

end MFG.Household
