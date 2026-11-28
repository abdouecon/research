import MFGExistence.Prop11iMain

/-!
# Proposition 11 (i): the first order condition and consumption at the limit

* `opt_state_unique`: two optimal plans from `(a, j, t)` agree almost everywhere (Lemma 19 (ii)
  for the shifted model);
* `foc_state`: for every optimal plan `c*` from `(a, j, t)` with `a > a̲`,
  `∂ₐ v_j(a, t) = (1/τ) E ∫₀^τ e^{-ρσ + R(t,t+σ)} u'(c*(σ)) dσ` for every small `τ > 0`;
* `foc_limit`: `(1/τ) E ∫₀^τ u'(c*(σ)) dσ → ∂ₐ v_j(a, t)` as `τ → 0`: the first order condition
  `u'(c*(t)) = ∂ₐ v_j(a, t)` at the starting date ("letting `τ → 0` in `W'(0) = ∂ₐ v_j(a, t)`");
* `consumption_at_limit`: along almost every path, at almost every date at which wealth is at the
  borrowing limit, consumption equals income at the limit, `c = y_j + r ā`; so consumption at the
  limit is at most `y_j + r(t) ā` and saving there is nonnegative (`saving_at_limit`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

variable (M : Model)

/-! ## Uniqueness and the first order condition -/

/-- **Two optimal plans from a state agree almost everywhere.** -/
theorem opt_state_unique {t a : ℝ} (ht : t < M.T) (ha : M.abar ≤ a) (j : Bool)
    {d₁ d₂ : ℝ → Path → ℝ} (h₁ : IsPlan d₁) (hf₁ : M.Feasible t a j d₁)
    (ho₁ : M.obj t a j d₁ = M.v j a t) (h₂ : IsPlan d₂) (hf₂ : M.Feasible t a j d₂)
    (ho₂ : M.obj t a j d₂ = M.v j a t) :
    ∀ᵐ p ∂(M.meas j (M.T - t)), d₁ p.1 p.2 = d₂ p.1 p.2 := by
  have hsupp : (M.shiftM t ht).Supp (Measure.dirac (a, j)) a := by
    unfold Supp; rw [ae_dirac_eq]; exact ⟨ha, le_rfl⟩
  obtain ⟨c, -, -, -, -, -, -, -, huniq, -⟩ :=
    (M.shiftM t ht).lemma19_ii (shiftM_tail ht) hsupp
  have key : ∀ d : ℝ → Path → ℝ, IsPlan d → M.Feasible t a j d → M.obj t a j d = M.v j a t →
      ∀ᵐ p ∂(M.meas j (M.T - t)), d p.1 p.2 = c p.1 ((a, j), p.2) := by
    intro d hd hfd hod
    have hF : (M.shiftM t ht).PFeas (Measure.dirac (a, j)) (liftP d) :=
      (pfeas_dirac ht a j (liftP d)).mpr hfd
    have hJ : (M.shiftM t ht).Jr (Measure.dirac (a, j)) (liftP d) =
        (M.shiftM t ht).Vr (Measure.dirac (a, j)) := by
      rw [Jr_dirac ht a j, sec_liftP, Vr_dirac ht a j, hod]
    have h := huniq (liftP d) (isPPlan_liftP hd) hF hJ
    rw [pmeasT_dirac ht a j, (measurableEmbedding_embX (a, j)).ae_map_iff] at h
    exact h
  filter_upwards [key d₁ h₁ hf₁ ho₁, key d₂ h₂ hf₂ ho₂] with p e1 e2
  rw [e1, e2]

/-- **The first order condition for every optimal plan.** For `t ∈ [0, T)`, `a > a̲` and every
optimal plan `c*` from `(a, j, t)`, `∂ₐ v_j(a, t) = (1/τ) E ∫₀^τ e^{-ρσ + R(t,t+σ)} u'(c*(σ)) dσ`
for every `τ ∈ (0, τ₀]`; on `[0, τ₀]` consumption is at least `c̲ > 0`. -/
theorem foc_state {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a) (j : Bool)
    {d : ℝ → Path → ℝ} (hd : IsPlan d) (hdf : M.Feasible t a j d)
    (hdo : M.obj t a j d = M.v j a t) :
    ∃ τ₀ cl : ℝ, 0 < τ₀ ∧ τ₀ ≤ M.T - t ∧ 0 < cl ∧
      (∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Icc 0 τ₀ → cl ≤ d p.1 p.2) ∧
      ∀ τ ∈ Ioc 0 τ₀, M.vderiv j a t =
        (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, exp (-(M.ρ * p.1) + M.Dt t p.1) *
          (d p.1 p.2) ^ (-M.γ) ∂(M.meas j (M.T - t)) := by
  obtain ⟨c, hc, hcf, hco, τ₀, cl, K, hτ₀, hτ₀T, hcl, hK, hfloor, -, hder⟩ :=
    M.prop11_i_differentiable h0t ht ha j
  have hu := M.opt_state_unique ht ha.le j hd hdf hdo hc hcf hco
  refine ⟨τ₀, cl, hτ₀, hτ₀T, hcl, ?_, fun τ hτ => ?_⟩
  · filter_upwards [hfloor, hu] with p hp e hpτ
    rw [e]; exact hp hpτ
  · rw [vderiv, (hder τ hτ).deriv]
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hu] with p e
    rw [e]

/-- **The first order condition at the starting date**, `u'(c*(t)) = ∂ₐ v_j(a, t)`: the average
marginal utility of the optimal plan over `[0, τ]` tends to `∂ₐ v_j(a, t)` as `τ → 0`. -/
theorem foc_limit {t a : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (ha : M.abar < a) (j : Bool)
    {d : ℝ → Path → ℝ} (hd : IsPlan d) (hdf : M.Feasible t a j d)
    (hdo : M.obj t a j d = M.v j a t) :
    Tendsto (fun τ => (1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, (d p.1 p.2) ^ (-M.γ)
      ∂(M.meas j (M.T - t))) (𝓝[>] 0) (𝓝 (M.vderiv j a t)) := by
  obtain ⟨τ₀, cl, hτ₀, hτ₀T, hcl, hfloor, hfoc⟩ := M.foc_state h0t ht ha j hd hdf hdo
  set μ := M.meas j (M.T - t) with hμ
  set L := M.ρ + M.rhat with hL
  have hL0 : 0 ≤ L := by rw [hL]; linarith [M.hρ, M.rhat_nonneg]
  have hB : 0 < cl ^ (-M.γ) := rpow_pos_of_pos hcl _
  -- the error bound `c̲^{-γ} (e^{Lτ} - 1)` on `(0, τ₀]`
  have hbound : ∀ τ ∈ Ioc 0 τ₀, |(1 / τ) * ∫ p in Icc 0 τ ×ˢ univ, (d p.1 p.2) ^ (-M.γ) ∂μ -
      M.vderiv j a t| ≤ cl ^ (-M.γ) * (exp (L * τ) - 1) := by
    intro τ hτ
    have hτ0 := hτ.1
    set S : Set (ℝ × Path) := Icc 0 τ ×ˢ univ with hSdef
    have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
    have hμS : (μ.restrict S) univ = ENNReal.ofReal τ := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hμ, meas, Measure.prod_prod,
        measure_univ, mul_one, Measure.restrict_apply measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc le_rfl (le_trans hτ.2 hτ₀T)), Real.volume_Icc,
        sub_zero]
    have : IsFiniteMeasure (μ.restrict S) := ⟨by rw [hμS]; exact ENNReal.ofReal_lt_top⟩
    have hfl : ∀ᵐ p ∂(μ.restrict S), cl ≤ d p.1 p.2 ∧ p.1 ∈ Icc 0 τ := by
      rw [ae_restrict_iff' hS]
      filter_upwards [hfloor] with p hp hpS
      have hpτ : p.1 ∈ Icc 0 τ := (mem_prod.mp hpS).1
      exact ⟨hp ⟨hpτ.1, le_trans hpτ.2 hτ.2⟩, hpτ⟩
    have hmeas1 : Measurable fun p : ℝ × Path => (d p.1 p.2) ^ (-M.γ) := hd.meas.pow_const _
    have hmeasE : Measurable fun p : ℝ × Path => exp (-(M.ρ * p.1) + M.Dt t p.1) :=
      ((measurable_fst.const_mul M.ρ).neg.add ((M.continuous_Dt t).measurable.comp
        measurable_fst)).exp
    have hle1 : ∀ᵐ p ∂(μ.restrict S), ‖(d p.1 p.2) ^ (-M.γ)‖ ≤ cl ^ (-M.γ) := by
      filter_upwards [hfl] with p ⟨hp, _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_pos_of_pos (by linarith) _).le]
      exact rpow_le_rpow_of_nonpos hcl hp (by linarith [M.hγ])
    have hint1 : Integrable (fun p : ℝ × Path => (d p.1 p.2) ^ (-M.γ)) (μ.restrict S) :=
      (integrable_const (cl ^ (-M.γ))).mono' hmeas1.aestronglyMeasurable hle1
    have hint2 : Integrable (fun p : ℝ × Path => exp (-(M.ρ * p.1) + M.Dt t p.1) *
        (d p.1 p.2) ^ (-M.γ)) (μ.restrict S) := by
      refine (integrable_const (exp (L * τ) * cl ^ (-M.γ))).mono'
        (hmeasE.mul hmeas1).aestronglyMeasurable ?_
      filter_upwards [hfl, hle1] with p ⟨hp, hpτ⟩ hp1
      rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul (exp_le_exp.mpr ?_) hp1 (norm_nonneg _) (exp_pos _).le
      have := le_abs_self (M.Dt t p.1)
      have := M.abs_Dt_le (t := t) hpτ.1
      have := mul_le_mul_of_nonneg_left hpτ.2 M.rhat_nonneg
      have := mul_nonneg M.hρ.le hpτ.1
      have := mul_le_mul_of_nonneg_left hpτ.2 hL0
      rw [hL] at *
      nlinarith
    have hdiff : ∀ᵐ p ∂(μ.restrict S), ‖(d p.1 p.2) ^ (-M.γ) -
        exp (-(M.ρ * p.1) + M.Dt t p.1) * (d p.1 p.2) ^ (-M.γ)‖ ≤
          cl ^ (-M.γ) * (exp (L * τ) - 1) := by
      filter_upwards [hfl, hle1] with p ⟨hp, hpτ⟩ hp1
      rw [show (d p.1 p.2) ^ (-M.γ) - exp (-(M.ρ * p.1) + M.Dt t p.1) * (d p.1 p.2) ^ (-M.γ) =
        (d p.1 p.2) ^ (-M.γ) * (1 - exp (-(M.ρ * p.1) + M.Dt t p.1)) by ring, norm_mul]
      have hx : |-(M.ρ * p.1) + M.Dt t p.1| ≤ L * τ := by
        have := M.abs_Dt_le (t := t) hpτ.1
        have h1 : |-(M.ρ * p.1) + M.Dt t p.1| ≤ M.ρ * p.1 + |M.Dt t p.1| := by
          have := abs_add_le (-(M.ρ * p.1)) (M.Dt t p.1)
          rw [abs_neg, abs_of_nonneg (mul_nonneg M.hρ.le hpτ.1)] at this
          exact this
        have := mul_le_mul_of_nonneg_left hpτ.2 M.rhat_nonneg
        have := mul_le_mul_of_nonneg_left hpτ.2 M.hρ.le
        rw [hL]; nlinarith
      have he : ‖1 - exp (-(M.ρ * p.1) + M.Dt t p.1)‖ ≤ exp (L * τ) - 1 := by
        rw [Real.norm_eq_abs]
        set x := -(M.ρ * p.1) + M.Dt t p.1
        rw [abs_le]
        constructor
        · have := exp_le_exp.mpr (le_trans (le_abs_self x) hx); linarith
        · have h1 : exp (-(L * τ)) ≤ exp x := exp_le_exp.mpr (by linarith [neg_abs_le x])
          have h2 : 1 ≤ exp (L * τ) * exp (-(L * τ)) := by rw [← exp_add]; simp
          have h3 : exp (-(L * τ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hτ0])
          have h4 : 1 ≤ exp (L * τ) := one_le_exp (by nlinarith [hτ0])
          nlinarith
      exact mul_le_mul hp1 he (norm_nonneg _) hB.le
    have hfocτ := hfoc τ hτ
    rw [hfocτ, ← mul_sub, ← integral_sub hint1 hint2, abs_mul, abs_of_pos (one_div_pos.mpr hτ0)]
    have hn := norm_integral_le_of_norm_le_const (μ := μ.restrict S) hdiff
    rw [Measure.real, hμS, ENNReal.toReal_ofReal hτ0.le, Real.norm_eq_abs] at hn
    calc 1 / τ * |∫ p in S, ((d p.1 p.2) ^ (-M.γ) -
          exp (-(M.ρ * p.1) + M.Dt t p.1) * (d p.1 p.2) ^ (-M.γ)) ∂μ| ≤
          1 / τ * (cl ^ (-M.γ) * (exp (L * τ) - 1) * τ) :=
            mul_le_mul_of_nonneg_left hn (one_div_pos.mpr hτ0).le
      _ = cl ^ (-M.γ) * (exp (L * τ) - 1) := by field_simp
  -- the bound tends to zero
  have hlim0 : Tendsto (fun τ => cl ^ (-M.γ) * (exp (L * τ) - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun τ : ℝ => cl ^ (-M.γ) * (exp (L * τ) - 1) := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, exp_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim0
  have hev : ∀ᶠ τ in 𝓝[>] (0:ℝ), τ ∈ Ioc 0 τ₀ :=
    Ioc_mem_nhdsGT hτ₀
  filter_upwards [hev] with τ hτ
  rw [Real.norm_eq_abs]
  exact hbound τ hτ

/-! ## Consumption at the limit -/

/-- **Consumption at the limit.** Along almost every path, at almost every date of `(0, T - t)`
at which wealth is at the borrowing limit, consumption equals income at the limit,
`c = y_j + r ā`: wealth has a minimum there, so its derivative `r a + y - c` vanishes. -/
theorem consumption_at_limit {t a : ℝ} (htT : t ≤ M.T) {j : Bool} {c : ℝ → Path → ℝ}
    (hf : M.Feasible t a j c) :
    ∀ᵐ ω ∂(M.P j), ∀ᵐ σ ∂(volume.restrict (Ioo 0 (M.T - t))),
      wealth M.y (M.Dt t) a j c σ ω = M.abar →
        c σ ω = M.y (state j σ ω) + M.r (t + σ) * M.abar := by
  have hH : 0 ≤ M.T - t := sub_nonneg.mpr htT
  have hrI : IntervalIntegrable (fun s => M.r (t + s)) volume 0 (M.T - t) := by
    refine (intervalIntegrable_const (c := M.rhat)).mono_fun
      (M.measurable_r_shift t).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg M.rhat_nonneg]
    exact M.abs_r_le _
  have h2 := hrI.ae_hasDerivAt_integral
  filter_upwards [hf] with ω ⟨hI, hw⟩
  set f : ℝ → ℝ := fun τ => exp (-M.Dt t τ) * (M.y (state j τ ω) - c τ ω) with hfdef
  have hfI : IntervalIntegrable f volume 0 (M.T - t) :=
    M.intervalIntegrable_wealth_t ⟨hH, le_rfl⟩ hI
  have h1 := hfI.ae_hasDerivAt_integral
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1, h2] with σ hσ1 hσ2 hσ heq
  have hσI : σ ∈ uIcc 0 (M.T - t) := by rw [uIcc_of_le hH]; exact ⟨hσ.1.le, hσ.2.le⟩
  have h0I : (0:ℝ) ∈ uIcc 0 (M.T - t) := by rw [uIcc_of_le hH]; exact ⟨le_rfl, hH⟩
  have dG := hσ1 hσI 0 h0I
  have dD : HasDerivAt (M.Dt t) (M.r (t + σ)) σ := by
    have e : M.Dt t = fun x => ∫ s in (0:ℝ)..x, M.r (t + s) := funext (M.Dt_eq_integral t)
    rw [e]; exact hσ2 hσI 0 h0I
  have dw : HasDerivAt (fun x => wealth M.y (M.Dt t) a j c x ω)
      (exp (M.Dt t σ) * M.r (t + σ) * (a + ∫ τ in (0:ℝ)..σ, f τ) + exp (M.Dt t σ) * f σ) σ :=
    dD.exp.mul (dG.const_add a)
  have hmin : IsLocalMin (fun x => wealth M.y (M.Dt t) a j c x ω) σ := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with x hx
    rw [heq]; exact hw x ⟨hx.1.le, hx.2.le⟩
  have hz := hmin.hasDerivAt_eq_zero dw
  have hw_eq : exp (M.Dt t σ) * (a + ∫ τ in (0:ℝ)..σ, f τ) = M.abar := heq
  have hf_eq : exp (M.Dt t σ) * f σ = M.y (state j σ ω) - c σ ω := by
    change exp (M.Dt t σ) * (exp (-M.Dt t σ) * (M.y (state j σ ω) - c σ ω)) = _
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have : M.r (t + σ) * (exp (M.Dt t σ) * (a + ∫ τ in (0:ℝ)..σ, f τ)) +
      exp (M.Dt t σ) * f σ = 0 := by
    rw [show M.r (t + σ) * (exp (M.Dt t σ) * (a + ∫ τ in (0:ℝ)..σ, f τ)) =
      exp (M.Dt t σ) * M.r (t + σ) * (a + ∫ τ in (0:ℝ)..σ, f τ) by ring]
    exact hz
  rw [hw_eq, hf_eq] at this
  linarith

/-- **Saving at the limit is nonnegative**: consumption at the limit is at most income at the
limit, `c ≤ y_j + r ā` (with equality), almost everywhere along almost every path. -/
theorem saving_at_limit {t a : ℝ} (htT : t ≤ M.T) {j : Bool} {c : ℝ → Path → ℝ}
    (hf : M.Feasible t a j c) :
    ∀ᵐ ω ∂(M.P j), ∀ᵐ σ ∂(volume.restrict (Ioo 0 (M.T - t))),
      wealth M.y (M.Dt t) a j c σ ω = M.abar →
        0 ≤ M.y (state j σ ω) + M.r (t + σ) * M.abar - c σ ω := by
  filter_upwards [M.consumption_at_limit htT hf] with ω hω
  filter_upwards [hω] with σ hσ heq
  rw [hσ heq]; simp

/-! ## The consumption function is nondecreasing in wealth -/

/-- The marginal value of wealth is nonincreasing in wealth above the limit (concavity). -/
theorem vderiv_antitone {t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (j : Bool) :
    AntitoneOn (fun a => M.vderiv j a t) (Ioi M.abar) := by
  have hc := (M.v_concave j ⟨h0t, ht.le⟩).subset Ioi_subset_Ici_self (convex_Ioi _)
  exact hc.antitoneOn_deriv fun x hx => (M.hasDerivAt_v h0t ht hx j).differentiableAt

/-- **The consumption function is nondecreasing in wealth** above the limit. -/
theorem cfun_monotone {t : ℝ} (h0t : 0 ≤ t) (ht : t < M.T) (j : Bool) :
    MonotoneOn (fun a => M.cfun j a t) (Ioi M.abar) := by
  intro x hx y hy hxy
  have h1 := M.vderiv_antitone h0t ht j hx hy hxy
  have hpos := M.vderiv_pos h0t ht hy j
  have hz : -1 / M.γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) M.hγ.le
  exact rpow_le_rpow_of_nonpos hpos h1 hz

end Model

end MFG.Household
