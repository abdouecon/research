import MFGExistence.Prop11iFeedMeas

/-!
# Proposition 11 (i): from the continuation to the path

Tools for the feedback representation of the optimal plan along the path.

* `sameHist_glue_noJump`, `contPlan_eq_noJump`: before the next jump of `ω` after `h`, the
  continuation of a plan along `ω`, evaluated on a future path that does not jump yet, is the plan
  along `ω` itself;
* `avg_path`: if the continuation has a positive floor and its average marginal utility over
  `[0, τ]` tends to `L`, then along `ω` the average marginal utility over `[h, h + τ]` tends to
  `L` (the paths on which income switches by `σ` have probability `1 - e^{-λσ}`);
* `lebesgue_right`: Lebesgue's differentiation theorem for right averages.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- Before the next jump of `ω` after `h`, the glue of `ω` at `h` with a path that does not jump
by `σ` has the history of `ω` up to `h + σ`. -/
lemma sameHist_glue_noJump {h σ : ℝ} {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω') (hh : 0 ≤ h)
    (hσ' : σ < ω' 0) (hJ : h + σ < jt (njumps h ω + 1) ω) :
    SameHist (h + σ) (glue h ω ω') ω := by
  intro τ hτ
  obtain ⟨hb1, -⟩ := hn.njumps_spec hh
  rcases lt_or_ge τ h with hlt | hge
  · rw [njumps_glue_of_lt hn hh hn' hτ.1 hlt]
  · have hτ' : 0 ≤ τ - h := by linarith
    have h1 : njumps τ (glue h ω ω') = njumps h ω := by
      have := njumps_glue_add hn hh hn' hτ'
      rw [show h + (τ - h) = τ by ring,
        njumps_eq_zero_of_lt (by linarith [hτ.2] : τ - h < ω' 0), Nat.add_zero] at this
      exact this
    have h2 : njumps τ ω = njumps h ω :=
      njumps_eq_of hn.nonneg (le_trans hb1 hge) (by linarith [hτ.2])
    rw [h1, h2]

namespace Model

variable (M : Model)

/-- Before the next jump of `ω` after `h`, the continuation along `ω` on a path that does not
jump yet is the plan along `ω`. -/
lemma contPlan_eq_noJump {h σ : ℝ} {c : ℝ → Path → ℝ} (hc : IsPlan c) {ω ω' : Path}
    (hn : Nice ω) (hn' : Nice ω') (hh : 0 ≤ h) (hσ : 0 ≤ σ) (hσ' : σ < ω' 0)
    (hJ : h + σ < jt (njumps h ω + 1) ω) : contPlan h c ω σ ω' = c (h + σ) ω :=
  hc.adapted (h + σ) (by linarith) _ _ (nice_glue hn hh hn') hn
    (sameHist_glue_noJump hn hn' hh hσ' hJ)

/-- **From the continuation to the path.** -/
lemma avg_path {h H' τ₀ cl L : ℝ} {i : Bool} {c : ℝ → Path → ℝ} (hc : IsPlan c) {ω : Path}
    (hn : Nice ω) (hh : 0 ≤ h) (hτ₀ : 0 < τ₀) (hτ₀H : τ₀ ≤ H') (hcl : 0 < cl)
    (hfloor : ∀ᵐ p ∂(M.meas i H'), p.1 ∈ Icc 0 τ₀ → cl ≤ contPlan h c ω p.1 p.2)
    (hlim : Tendsto (fun τ => (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ,
      (contPlan h c ω p.1 p.2) ^ (-M.γ) ∂(M.meas i H')) (𝓝[>] 0) (𝓝 L)) :
    ∃ δ > 0, (∀ᵐ σ ∂(volume.restrict (Icc 0 δ)), cl ≤ c (h + σ) ω) ∧
      Tendsto (fun τ => (1 / τ) * ∫ σ in Icc 0 τ, (c (h + σ) ω) ^ (-M.γ)) (𝓝[>] 0) (𝓝 L) := by
  have hdP : IsPlan (contPlan h c ω) := isPlan_contPlan hh hc hn
  obtain ⟨-, hb2⟩ := hn.njumps_spec hh
  set δJ := jt (njumps h ω + 1) ω - h with hδJ
  have hδJ0 : 0 < δJ := by rw [hδJ]; linarith
  set δ := min τ₀ (δJ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hτ₀ (half_pos hδJ0)
  have hδτ : δ ≤ τ₀ := min_le_left _ _
  have hδJ' : δ < δJ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδJ0)
  have heq : ∀ σ ∈ Icc 0 δ, ∀ ω', Nice ω' → σ < ω' 0 → contPlan h c ω σ ω' = c (h + σ) ω :=
    fun σ hσ ω' hn' hσ' => contPlan_eq_noJump hc hn hn' hh hσ.1 hσ'
      (by rw [hδJ] at hδJ'; linarith [hσ.2])
  -- the floor of the continuation, for almost every date
  have hfl2 := Measure.ae_ae_of_ae_prod hfloor
  have hfl3 : ∀ᵐ σ ∂(volume.restrict (Icc 0 δ)), ∀ᵐ ω' ∂(M.P i), cl ≤ contPlan h c ω σ ω' := by
    have hsub : Icc (0:ℝ) δ ⊆ Icc 0 H' := Icc_subset_Icc le_rfl (hδτ.trans hτ₀H)
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hfl2,
      ae_restrict_mem measurableSet_Icc] with σ hσ hσI
    filter_upwards [hσ] with ω' hω'
    exact hω' ⟨hσI.1, hσI.2.trans hδτ⟩
  -- the floor along `ω`: a positive mass of future paths does not jump yet
  have hflω : ∀ᵐ σ ∂(volume.restrict (Icc 0 δ)), cl ≤ c (h + σ) ω := by
    filter_upwards [hfl3, ae_restrict_mem measurableSet_Icc] with σ hσ hσI
    have hpos : M.P i {ω' | σ < ω' 0} ≠ 0 := by
      rw [M.P_no_jump i hσI.1]; exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
    have hae : ∀ᵐ ω' ∂((M.P i).restrict {ω' | σ < ω' 0}),
        Nice ω' ∧ cl ≤ contPlan h c ω σ ω' :=
      ae_restrict_of_ae ((M.ae_nice i).and hσ)
    obtain ⟨ω', hω'S, hω'n, hω'c⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos hae
    rw [← heq σ hσI ω' hω'n hω'S]; exact hω'c
  refine ⟨δ, hδ0, hflω, ?_⟩
  set B := cl ^ (-M.γ) with hB
  have hB0 : 0 ≤ B := (rpow_pos_of_pos hcl _).le
  have hmc : Measurable fun σ : ℝ => (c (h + σ) ω) ^ (-M.γ) := by
    have : Measurable fun σ : ℝ => c (h + σ) ω :=
      hc.meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)
    exact this.pow_const _
  have hmd : Measurable fun p : ℝ × Path => (contPlan h c ω p.1 p.2) ^ (-M.γ) :=
    hdP.meas.pow_const _
  -- the error bound on `(0, δ]`
  have hbound : ∀ τ ∈ Ioc 0 δ, ‖(1 / τ) * (∫ σ in Icc 0 τ, (c (h + σ) ω) ^ (-M.γ)) -
      (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, (contPlan h c ω p.1 p.2) ^ (-M.γ) ∂(M.meas i H')‖ ≤
        2 * B * (1 - exp (-(M.lam i * τ))) := by
    intro τ hτ
    have hτ0 := hτ.1
    have hτδ := hτ.2
    have hτH : τ ≤ H' := hτδ.trans (hδτ.trans hτ₀H)
    have hsubδ : Icc (0:ℝ) τ ⊆ Icc 0 δ := Icc_subset_Icc le_rfl hτδ
    have hrest : (M.meas i H').restrict (Icc 0 τ ×ˢ univ) =
        (volume.restrict (Icc 0 τ)).prod (M.P i) := by
      rw [meas, ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc le_rfl hτH), Measure.restrict_univ]
    have hflP : ∀ᵐ p ∂((volume.restrict (Icc 0 τ)).prod (M.P i)), cl ≤ contPlan h c ω p.1 p.2 := by
      rw [← hrest]
      have := ae_restrict_of_ae (s := Icc 0 τ ×ˢ univ) hfloor
      filter_upwards [this, ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)]
        with p hp hpS
      exact hp ⟨(mem_prod.mp hpS).1.1, (mem_prod.mp hpS).1.2.trans (hτδ.trans hδτ)⟩
    have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) τ)) := by
      refine ⟨?_⟩; rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; simp
    have hintd : Integrable (fun p : ℝ × Path => (contPlan h c ω p.1 p.2) ^ (-M.γ))
        ((volume.restrict (Icc 0 τ)).prod (M.P i)) := by
      refine (integrable_const B).mono' hmd.aestronglyMeasurable ?_
      filter_upwards [hflP] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hdP.nonneg _ _) _)]
      exact rpow_le_rpow_of_nonpos hcl hp (by linarith [M.hγ])
    have hflωτ : ∀ᵐ σ ∂(volume.restrict (Icc 0 τ)), cl ≤ c (h + σ) ω :=
      ae_mono (Measure.restrict_mono hsubδ le_rfl) hflω
    have hintc : Integrable (fun σ : ℝ => (c (h + σ) ω) ^ (-M.γ)) (volume.restrict (Icc 0 τ)) := by
      refine (integrable_const B).mono' hmc.aestronglyMeasurable ?_
      filter_upwards [hflωτ] with σ hσ
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hc.nonneg _ _) _)]
      exact rpow_le_rpow_of_nonpos hcl hσ (by linarith [M.hγ])
    have hI1 : ∫ p in Icc 0 τ ×ˢ univ, (contPlan h c ω p.1 p.2) ^ (-M.γ) ∂(M.meas i H') =
        ∫ σ in Icc 0 τ, ∫ ω', (contPlan h c ω σ ω') ^ (-M.γ) ∂(M.P i) := by
      rw [hrest, integral_prod _ hintd]
    have hinner := hintd.integral_prod_left
    -- the inner difference, for almost every date
    have hdiff : ∀ᵐ σ ∂(volume.restrict (Icc 0 τ)), ‖(c (h + σ) ω) ^ (-M.γ) -
        ∫ ω', (contPlan h c ω σ ω') ^ (-M.γ) ∂(M.P i)‖ ≤ 2 * B * (1 - exp (-(M.lam i * τ))) := by
      filter_upwards [ae_mono (Measure.restrict_mono hsubδ le_rfl) hfl3, hflωτ,
        ae_restrict_mem measurableSet_Icc] with σ hσ hσc hσI
      have hσδ : σ ∈ Icc 0 δ := ⟨hσI.1, hσI.2.trans hτδ⟩
      have hint1 : Integrable (fun ω' => (contPlan h c ω σ ω') ^ (-M.γ)) (M.P i) := by
        refine (integrable_const B).mono' ?_ ?_
        · exact (hmd.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · filter_upwards [hσ] with ω' hω'
          rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hdP.nonneg _ _) _)]
          exact rpow_le_rpow_of_nonpos hcl hω' (by linarith [M.hγ])
      have hS : MeasurableSet {ω' : Path | ω' 0 ≤ σ} :=
        measurableSet_le (measurable_pi_apply 0) measurable_const
      have e1 : (c (h + σ) ω) ^ (-M.γ) - ∫ ω', (contPlan h c ω σ ω') ^ (-M.γ) ∂(M.P i) =
          ∫ ω', ((c (h + σ) ω) ^ (-M.γ) - (contPlan h c ω σ ω') ^ (-M.γ)) ∂(M.P i) := by
        rw [integral_sub (integrable_const _) hint1, integral_const, probReal_univ, one_smul]
      rw [e1]
      have hpt : ∀ᵐ ω' ∂(M.P i), ‖(c (h + σ) ω) ^ (-M.γ) - (contPlan h c ω σ ω') ^ (-M.γ)‖ ≤
          {ω' : Path | ω' 0 ≤ σ}.indicator (fun _ => 2 * B) ω' := by
        filter_upwards [hσ, M.ae_nice i] with ω' hω' hn'
        by_cases hS' : ω' 0 ≤ σ
        · rw [indicator_of_mem (show ω' ∈ {ω' : Path | ω' 0 ≤ σ} from hS'), Real.norm_eq_abs]
          have h1 : (c (h + σ) ω) ^ (-M.γ) ≤ B :=
            rpow_le_rpow_of_nonpos hcl hσc (by linarith [M.hγ])
          have h2 : (contPlan h c ω σ ω') ^ (-M.γ) ≤ B :=
            rpow_le_rpow_of_nonpos hcl hω' (by linarith [M.hγ])
          have h3 := rpow_nonneg (hc.nonneg (h + σ) ω) (-M.γ)
          have h4 := rpow_nonneg (hdP.nonneg σ ω') (-M.γ)
          rw [abs_le]; constructor <;> linarith
        · rw [indicator_of_notMem (show ω' ∉ {ω' : Path | ω' 0 ≤ σ} from hS'),
            heq σ hσδ ω' hn' (not_le.mp hS'), sub_self, norm_zero]
      have hmono := norm_integral_le_of_norm_le (g := {ω' : Path | ω' 0 ≤ σ}.indicator
        (fun _ => 2 * B)) ((integrable_const (2 * B)).indicator hS) hpt
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at hmono
      have hprob : (M.P i).real {ω' : Path | ω' 0 ≤ σ} = 1 - exp (-(M.lam i * σ)) := by
        have hc' : {ω' : Path | ω' 0 ≤ σ} = {ω' : Path | σ < ω' 0}ᶜ := by
          ext ω'; simp [not_lt]
        rw [hc', probReal_compl_eq_one_sub (measurableSet_lt measurable_const
          (measurable_pi_apply 0)), measureReal_def, M.P_no_jump i hσI.1,
          ENNReal.toReal_ofReal (exp_pos _).le]
      rw [hprob] at hmono
      have hmon : 1 - exp (-(M.lam i * σ)) ≤ 1 - exp (-(M.lam i * τ)) := by
        have : exp (-(M.lam i * τ)) ≤ exp (-(M.lam i * σ)) :=
          exp_le_exp.mpr (by nlinarith [(M.hlam i).le, hσI.2])
        linarith
      calc _ ≤ (1 - exp (-(M.lam i * σ))) * (2 * B) := hmono
        _ ≤ (1 - exp (-(M.lam i * τ))) * (2 * B) :=
            mul_le_mul_of_nonneg_right hmon (by positivity)
        _ = 2 * B * (1 - exp (-(M.lam i * τ))) := by ring
    have hsum : ‖∫ σ in Icc 0 τ, ((c (h + σ) ω) ^ (-M.γ) -
        ∫ ω', (contPlan h c ω σ ω') ^ (-M.γ) ∂(M.P i))‖ ≤
          2 * B * (1 - exp (-(M.lam i * τ))) * τ := by
      have := norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0:ℝ) τ)) hdiff
      rwa [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hτ0.le] at this
    rw [hI1, ← mul_sub, ← integral_sub hintc hinner, norm_mul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hτ0)]
    calc 1 / τ * ‖∫ σ in Icc 0 τ, ((c (h + σ) ω) ^ (-M.γ) -
          ∫ ω', (contPlan h c ω σ ω') ^ (-M.γ) ∂(M.P i))‖ ≤
          1 / τ * (2 * B * (1 - exp (-(M.lam i * τ))) * τ) :=
            mul_le_mul_of_nonneg_left hsum (one_div_pos.mpr hτ0).le
      _ = 2 * B * (1 - exp (-(M.lam i * τ))) := by field_simp
  -- squeeze
  have hlim0 : Tendsto (fun τ => 2 * B * (1 - exp (-(M.lam i * τ)))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun τ : ℝ => 2 * B * (1 - exp (-(M.lam i * τ))) := by fun_prop
    have := hcont.tendsto 0
    simp only [mul_zero, neg_zero, exp_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ0
  have hdiff0 : Tendsto (fun τ => (1 / τ) * (∫ σ in Icc 0 τ, (c (h + σ) ω) ^ (-M.γ)) -
      (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, (contPlan h c ω p.1 p.2) ^ (-M.γ) ∂(M.meas i H'))
      (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (hev.mono fun τ hτ => hbound τ hτ) hlim0
  have := hdiff0.add hlim
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- **Lebesgue's differentiation theorem for right averages.** For a bounded measurable
function, at almost every point of `[0, A]` the averages over `[x, x + 1/(k+1)]` converge to the
value at `x`. -/
lemma lebesgue_right {g : ℝ → ℝ} (hg : Measurable g) {n : ℝ} (hgn : ∀ x, |g x| ≤ n) (A : ℝ) :
    ∀ᵐ x ∂volume, x ∈ Icc 0 A → Tendsto (fun k : ℕ => ((k : ℝ) + 1) *
      ∫ σ in Icc 0 (1 / ((k : ℝ) + 1)), g (x + σ)) atTop (𝓝 (g x)) := by
  have hI : IntervalIntegrable g volume 0 (A + 1) := by
    refine (intervalIntegrable_const (c := n)).mono_fun hg.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs]
    exact le_trans (hgn x) (le_abs_self n)
  filter_upwards [hI.ae_hasDerivAt_integral] with x hx hxA
  have hA0 : 0 ≤ A + 1 := by linarith [hxA.1, hxA.2]
  have hxI : x ∈ uIcc 0 (A + 1) := by rw [uIcc_of_le hA0]; exact ⟨hxA.1, by linarith [hxA.2]⟩
  have h0I : (0:ℝ) ∈ uIcc 0 (A + 1) := by rw [uIcc_of_le hA0]; exact ⟨le_rfl, hA0⟩
  have hd := hx hxI 0 h0I
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hseq : Tendsto (fun k : ℕ => x + 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add x
      rwa [add_zero] at this
    · exact Eventually.of_forall fun k => by
        simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        positivity
  refine (hd.comp hseq).congr fun k => ?_
  have hk : (0:ℝ) < (k : ℝ) + 1 := by positivity
  have hδ : 0 < 1 / ((k : ℝ) + 1) := by positivity
  simp only [Function.comp_apply, slope_def_field]
  have hgi : ∀ u w : ℝ, IntervalIntegrable g volume u w := fun u w =>
    (intervalIntegrable_const (c := n)).mono_fun hg.aestronglyMeasurable
      (ae_of_all _ fun x => by
        simp only [Real.norm_eq_abs]; exact le_trans (hgn x) (le_abs_self n))
  rw [intervalIntegral.integral_interval_sub_left (hgi 0 _) (hgi 0 x),
    show x + 1 / ((k : ℝ) + 1) - x = 1 / ((k : ℝ) + 1) by ring]
  have e2 : ∫ s in x..(x + 1 / ((k : ℝ) + 1)), g s =
      ∫ σ in Icc 0 (1 / ((k : ℝ) + 1)), g (x + σ) := by
    have := intervalIntegral.integral_comp_add_left g x (a := 0) (b := 1 / ((k : ℝ) + 1))
    rw [add_zero] at this
    rw [← this, intervalIntegral.integral_of_le hδ.le, integral_Icc_eq_integral_Ioc]
  rw [e2]
  field_simp

end Model

end MFG.Household
