import MFGExistence.Theorem4Model

/-!
# Proposition 3 (debt overhang) for the model

With logarithmic utility and bonds in zero net supply, `B = 0`, the household bounds aggregate:

* Lemma 2 gives `C_r(t) ≥ ρ W⁺(t)` for gross claims `W⁺(t) = E a(t)⁺` (`lemma2_aggregate_model`);
* the lower bound (15) of Lemma 20 gives `C_r(t) ≥ ρ (M_r(t) + |a̲|)`
  (`lemma20_log_aggregate_model`).

Debtors repay at a bounded speed (`debt_repay`), so when bonds clear, gross claims equal gross debt
and `W⁺(t) ≥ W⁺(0) - K t` (`grossW_ge`). Clearing at every date means `E a(t) = 0`, which by the
wealth formula reads `∫₀ᵗ e^{-R} (Y - C) = 0`. A floor on `C` above `Y(0)` near date zero
contradicts this (`no_clearing_pv`). This gives `proposition3_model_opt` for the optimal plan of the
problem on `[0, ∞)`, and `proposition3_model` for every plan that maximizes `J_r`, which is the
paper's Definition 1 of an equilibrium.

The rate paths of the model lie below the debt service ceiling, as Definition 1 requires of an
equilibrium (`ess sup r < r_c`). Below the ceiling the scaling deviation of Lemma 20 is available
with the constant base `a̲`, which is why the second claim needs no mass of households at the
limit: that hypothesis of the paper rules out rates above the ceiling.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- **No clearing in present value.** If excess supply `D = Y - C` is at most `-g < 0` almost
everywhere near date zero, then `∫₀ᵗ w D < 0` for small `t > 0`, for every continuous positive
weight `w`; so `∫₀ᵗ w D = 0` cannot hold for all `t ∈ (0, t₁]`. -/
theorem no_clearing_pv {D w : ℝ → ℝ} {g t1 : ℝ} (ht1 : 0 < t1) (hg : 0 < g)
    (hw : Continuous w) (hwpos : ∀ s, 0 < w s)
    (hint : IntervalIntegrable (fun s => w s * D s) volume 0 t1)
    (gap : ∃ δ > 0, ∀ᵐ s, s ∈ Icc 0 δ → D s ≤ -g)
    (clearing : ∀ t ∈ Ioc 0 t1, ∫ s in (0:ℝ)..t, w s * D s = 0) : False := by
  obtain ⟨δ, hδ, hD⟩ := gap
  obtain ⟨t, ht⟩ : ∃ t, t = min t1 δ := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; exact lt_min ht1 hδ
  have htI : t ∈ Ioc 0 t1 := ⟨htpos, by rw [ht]; exact min_le_left _ _⟩
  have htδ : t ≤ δ := by rw [ht]; exact min_le_right _ _
  have hint' : IntervalIntegrable (fun s => w s * D s) volume 0 t := by
    refine hint.mono_set ?_
    rw [uIcc_of_le htpos.le, uIcc_of_le ht1.le]
    exact Icc_subset_Icc le_rfl htI.2
  have hwg : Continuous fun s => w s * g := hw.mul continuous_const
  have hle : ∫ s in (0:ℝ)..t, w s * D s ≤ ∫ s in (0:ℝ)..t, -(w s * g) := by
    refine intervalIntegral.integral_mono_ae_restrict htpos.le hint'
      (hwg.neg.intervalIntegrable _ _) ?_
    change ∀ᵐ s ∂(volume.restrict (Icc 0 t)), w s * D s ≤ -(w s * g)
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hD] with s hs hs'
    have h2 : w s * D s ≤ w s * (-g) :=
      mul_le_mul_of_nonneg_left (hs ⟨hs'.1, le_trans hs'.2 htδ⟩) (hwpos s).le
    rw [mul_neg] at h2
    exact h2
  have hpos : 0 < ∫ s in (0:ℝ)..t, w s * g :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hwg.intervalIntegrable _ _)
      (fun s _ => mul_pos (hwpos s) hg) htpos
  rw [clearing t htI, intervalIntegral.integral_neg] at hle
  linarith

namespace Model

variable {M : Model} {c : ℝ → IState × Path → ℝ}

/-- Gross claims `W⁺(t) = E a(t)⁺`. -/
noncomputable def grossW (M : Model) (ν : Measure IState) (c : ℝ → IState × Path → ℝ) (t : ℝ) :
    ℝ :=
  ∫ p, max (M.pw c t p) 0 ∂(M.popP ν)

/-- The speed at which debtors can repay, `K = r̂ |a̲| + y₂ e^{r̂ T}`. -/
noncomputable def Krep (M : Model) : ℝ := M.rhat * (-M.abar) + M.y true * exp (M.rhat * M.T)

lemma Krep_nonneg (M : Model) : 0 ≤ M.Krep :=
  add_nonneg (mul_nonneg M.rhat_nonneg (neg_nonneg.2 M.habar))
    (mul_nonneg (M.y_nonneg true) (exp_pos _).le)

lemma max_zero_eq (x : ℝ) : max x 0 = x + max (-x) 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring

/-- The law of initial states is the first marginal of the law of households. -/
lemma integral_popP_fst {ν : Measure IState} [IsProbabilityMeasure ν] {f : IState → ℝ}
    (hf : Measurable f) : ∫ p, f p.1 ∂(M.popP ν) = ∫ x, f x ∂ν := by
  have e : (M.popP ν).map Prod.fst = ν := by
    unfold popP; rw [← Measure.fst, Measure.fst_compProd]
  calc ∫ p, f p.1 ∂(M.popP ν) = ∫ x, f x ∂((M.popP ν).map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ x, f x ∂ν := by rw [e]

/-! ## Aggregate income near date zero -/

lemma measurable_yPath_pop (M : Model) (t : ℝ) :
    Measurable fun p : IState × Path => M.yPath p t := by
  unfold yPath
  exact (measurable_from_top (f := M.y)).comp (measurable_state_pop t)

lemma yPath_eq_of_lt (p : IState × Path) {s : ℝ} (hs : s < p.2 0) : M.yPath p s = M.y p.1.2 := by
  unfold yPath; rw [state_of_lt hs]

/-- Aggregate income (`aggY`) at date zero is `Y(0) = ∫ y_j dν`. -/
lemma aggY_zero {ν : Measure IState} [IsProbabilityMeasure ν] :
    M.aggY ν 0 = ∫ x, M.y x.2 ∂ν := by
  have h : ∀ᵐ p ∂(M.popP ν), M.yPath p 0 = M.y p.1.2 := by
    filter_upwards [M.lk_ae_nice ν] with p hn
    exact yPath_eq_of_lt (M := M) p (hn.1 0)
  unfold aggY
  rw [integral_congr_ae h]
  exact integral_popP_fst (M := M) (f := fun x : IState => M.y x.2)
    ((measurable_from_top (f := M.y)).comp measurable_snd)

/-- Aggregate income is right continuous at date zero: no household changes state at once. -/
lemma aggY_le_near_zero {ν : Measure IState} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc 0 δ, M.aggY ν s ≤ M.aggY ν 0 + ε := by
  have hT : Tendsto (M.aggY ν) (𝓝[≥] 0) (𝓝 (M.aggY ν 0)) := by
    unfold aggY
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M.y true)
      (Eventually.of_forall fun s => (M.measurable_yPath_pop s).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun p => ?_) (integrable_const _) ?_
    · rw [Real.norm_eq_abs, yPath, abs_of_nonneg (M.y_nonneg _)]
      exact M.y_le _
    · filter_upwards [M.lk_ae_nice ν] with p hn
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsGE (hn.1 0)] with s hs
      rw [yPath_eq_of_lt (M := M) p hs.2, yPath_eq_of_lt (M := M) p (hn.1 0)]
  have hev : ∀ᶠ s in 𝓝[≥] (0:ℝ), M.aggY ν s < M.aggY ν 0 + ε :=
    (tendsto_order.1 hT).2 _ (lt_add_of_pos_right _ hε)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hu0 : 0 < u := hu
  refine ⟨u / 2, by linarith, fun s hs => le_of_lt (hsub ⟨hs.1, by linarith [hs.2]⟩)⟩

/-! ## Lemma 2 and Lemma 20 (15), aggregated -/

lemma integrable_pw {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    Integrable (fun p => M.pw c t p) (M.popP ν) := by
  have hpwm : Measurable fun p => M.pw c t p := by
    have := (M.measurable_pw_joint hc.meas).comp (measurable_const.prodMk measurable_id
      (f := fun _ : IState × Path => t))
    simpa only [Function.comp_def, id] using this
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := ⟨_, rfl⟩
  refine Integrable.of_bound hpwm.aestronglyMeasurable (|M.abar| + |Wm|) ?_
  filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA
  have h1 : M.abar ≤ M.pw c t p := (hp t ht.1).2
  have h2 : M.pw c t p ≤ Wm := by
    rw [hWm]
    exact (M.lemma19_i_path (A0 := max A0 0) (le_max_right _ _) (le_trans hA.2 (le_max_left _ _))
      (j := p.1.2) (c := sec c p.1) (ω := p.2) (fun s => hc.nonneg s _) (hp M.T M.hT.le).1).1 t ht
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le M.abar, le_abs_self Wm, abs_nonneg M.abar, abs_nonneg Wm]

/-- Aggregating a household floor `g(a(t)) ≤ c(t)`, for continuous `g`, over almost every date
of `[0, T]`. -/
lemma aggregate_floor (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → g (M.pw c q.1 q.2) ≤ c q.1 q.2) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)), ∫ p, g (M.pw c t p) ∂(M.popP ν) ≤ M.aggC ν c t := by
  have hW := ae_wealth_bounds hsupp hc hf
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := ⟨_, rfl⟩
  obtain ⟨Cg, hCg⟩ :=
    (isCompact_Icc (a := M.abar) (b := Wm)).exists_bound_of_continuousOn hg.continuousOn
  have hB := st_cons_bound htail hsupp hc hf hJb hopt
  have hall : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      g (M.pw c q.1 q.2) ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ M.Cbar A0 ∧
        (M.abar ≤ M.pw c q.1 q.2 ∧ M.pw c q.1 q.2 ≤ Wm) := by
    filter_upwards [h, hB, hW] with q h1 h2 h3 hq
    exact ⟨h1 hq, h2 hq, by rw [hWm]; exact h3 hq⟩
  filter_upwards [ae_dates_of_ae hall] with t ⟨_, hp⟩
  have hpwm : Measurable fun p => M.pw c t p := by
    have := (M.measurable_pw_joint hc.meas).comp (measurable_const.prodMk measurable_id
      (f := fun _ : IState × Path => t))
    simpa only [Function.comp_def, id] using this
  have hcm : Measurable fun p => c t p := hc.meas.comp (measurable_const.prodMk measurable_id)
  have hgi : Integrable (fun p => g (M.pw c t p)) (M.popP ν) := by
    refine Integrable.of_bound (hg.measurable.comp hpwm).aestronglyMeasurable Cg ?_
    filter_upwards [hp] with p hp'
    exact hCg _ hp'.2.2
  have hci : Integrable (fun p => c t p) (M.popP ν) := by
    refine Integrable.of_bound hcm.aestronglyMeasurable (M.Cbar A0) ?_
    filter_upwards [hp] with p hp'
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _)]
    exact hp'.2.1
  exact integral_mono_ae hgi hci (hp.mono fun p hp' => hp'.1)

/-- **Lemma 2, aggregated** (`u = log`): `ρ W⁺(t) ≤ C_r(t)` for almost every `t ∈ [0, T]`, where
`W⁺(t) = E a(t)⁺` are gross claims. This is the hypothesis `lemma2_aggregate` of
`proposition3_creditors`, for almost every date. -/
theorem lemma2_aggregate_model (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ = 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)), M.ρ * M.grossW ν c t ≤ M.aggC ν c t := by
  have h := lemma2 htail hsupp hγ hc hf hJb hopt
  have h' : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      M.ρ * max (M.pw c q.1 q.2) 0 ≤ c q.1 q.2 := by
    filter_upwards [h] with q hq hT
    rcases le_total (M.pw c q.1 q.2) 0 with h0 | h0
    · rw [max_eq_right h0, mul_zero]; exact hc.nonneg _ _
    · rw [max_eq_left h0]; exact hq hT
  filter_upwards [aggregate_floor htail hsupp hc hf hJb hopt (g := fun x => M.ρ * max x 0)
    (continuous_const.mul (continuous_id.max continuous_const)) h'] with t ht
  have e : ∫ p, M.ρ * max (M.pw c t p) 0 ∂(M.popP ν) = M.ρ * M.grossW ν c t :=
    integral_const_mul _ _
  rw [← e]
  exact ht

/-- **Lemma 20 (15), aggregated, with logarithmic utility**: `ρ (M_r(t) + |a̲|) ≤ C_r(t)` for
almost every `t ∈ [0, T]`. -/
theorem lemma20_log_aggregate_model (htail : M.Tail) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ = 1) (hc : IsPPlan c)
    (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)), M.ρ * (M.aggW ν c t - M.abar) ≤ M.aggC ν c t := by
  have h := lemma20_lower_log htail hsupp hγ hc hf hJb hopt
  filter_upwards [aggregate_floor htail hsupp hc hf hJb hopt (g := fun x => M.ρ * (x - M.abar))
    (continuous_const.mul (continuous_id.sub continuous_const)) h,
    ae_restrict_mem measurableSet_Icc] with t ht htT
  have hpwi := integrable_pw hsupp hc hf htT
  have e : ∫ p, M.ρ * (M.pw c t p - M.abar) ∂(M.popP ν) = M.ρ * (M.aggW ν c t - M.abar) := by
    rw [integral_const_mul, integral_sub hpwi (integrable_const _), integral_const, probReal_univ,
      one_smul]
    rfl
  rw [← e]
  exact ht

/-! ## Debtors repay at a bounded speed -/

/-- **Debtors repay at a bounded speed.** With nonnegative consumption and initial wealth above
the limit, debt falls by at most `K s` by date `s ∈ [0, T]`: `a(s)⁻ ≥ a(0)⁻ - K s`. -/
lemma debt_repay (hc : IsPPlan c) (p : IState × Path) (hA : M.abar ≤ p.1.1) {s : ℝ}
    (hs : s ∈ Icc 0 M.T) (hci : IntervalIntegrable (fun τ => c τ p) volume 0 s) :
    max (-p.1.1) 0 - M.Krep * s ≤ max (-M.pw c s p) 0 := by
  have hK := M.Krep_nonneg
  rcases le_or_gt 0 p.1.1 with ha | ha
  · rw [max_eq_right (neg_nonpos.2 ha)]
    have : 0 ≤ M.Krep * s := mul_nonneg hK hs.1
    linarith [le_max_right (-M.pw c s p) 0]
  rw [max_eq_left (neg_nonneg.2 ha.le)]
  obtain ⟨E, hE⟩ : ∃ E, E = exp (M.rhat * M.T) := ⟨_, rfl⟩
  have hint : IntervalIntegrable
      (fun τ => exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)) volume 0 s := by
    have h1 := M.intervalIntegrable_ey p.1.2 p.2 0 s
    have h2 : IntervalIntegrable (fun τ => exp (-M.R τ) * c τ p) volume 0 s :=
      hci.continuousOn_mul (Real.continuous_exp.comp M.continuous_R.neg).continuousOn
    simp only [mul_sub]
    exact h1.sub h2
  -- income adds at most `y₂ e^{r̂ T} s`
  have hI : exp (M.R s) * ∫ τ in (0:ℝ)..s, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p) ≤
      M.y true * E * s := by
    rw [← intervalIntegral.integral_const_mul]
    have hle : ∫ τ in (0:ℝ)..s, exp (M.R s) * (exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p))
        ≤ ∫ τ in (0:ℝ)..s, M.y true * E := by
      refine intervalIntegral.integral_mono_on hs.1 (hint.const_mul _) intervalIntegrable_const
        (fun τ hτ => ?_)
      have hR : M.R s - M.R τ ≤ M.rhat * M.T := by
        have h' : |s - τ| ≤ M.T := by
          rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2, hs.1, hs.2]
        calc M.R s - M.R τ ≤ |M.R s - M.R τ| := le_abs_self _
          _ ≤ M.rhat * |s - τ| := M.R_lip s τ
          _ ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left h' M.rhat_nonneg
      have he : exp (M.R s) * exp (-M.R τ) ≤ E := by
        rw [← exp_add, hE]; exact exp_le_exp.2 (by linarith)
      have hy : M.y (state p.1.2 τ p.2) - c τ p ≤ M.y true := by
        have := M.y_le (state p.1.2 τ p.2); have := hc.nonneg τ p; linarith
      have hpos : 0 < exp (M.R s) * exp (-M.R τ) := by positivity
      calc exp (M.R s) * (exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p))
          = (exp (M.R s) * exp (-M.R τ)) * (M.y (state p.1.2 τ p.2) - c τ p) := by ring
        _ ≤ (exp (M.R s) * exp (-M.R τ)) * M.y true := mul_le_mul_of_nonneg_left hy hpos.le
        _ ≤ E * M.y true := mul_le_mul_of_nonneg_right he (M.y_nonneg true)
        _ = M.y true * E := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    linarith
  -- interest raises the debt by at most `r̂ |a̲| s`
  have hD : exp (M.R s) * p.1.1 ≤ p.1.1 + M.rhat * s * (-M.abar) := by
    have h1 : M.R s + 1 ≤ exp (M.R s) := add_one_le_exp _
    have h2 : -M.R s ≤ M.rhat * s := M.neg_R_le s hs.1
    have h3 : (exp (M.R s) - 1) * p.1.1 ≤ (-(M.rhat * s)) * p.1.1 :=
      mul_le_mul_of_nonpos_right (by linarith) ha.le
    have h4 : M.rhat * s * (-p.1.1) ≤ M.rhat * s * (-M.abar) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg M.rhat_nonneg hs.1)
    linarith
  have hKs : M.Krep * s = M.rhat * s * (-M.abar) + M.y true * E * s := by
    unfold Krep; rw [hE]; ring
  have hpw : M.pw c s p ≤ p.1.1 + M.Krep * s := by
    rw [M.pw_eq, mul_add, hKs]
    linarith
  linarith [le_max_left (-M.pw c s p) 0]

/-- **Repayment, aggregated.** If bonds clear at `s ∈ [0, T]` with `B = 0`, gross claims equal
gross debt, so they are at least the initial gross debt minus `K s`. -/
lemma grossW_ge {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    (hc : IsPPlan c) (hf : M.PFeasI ν c) {s : ℝ} (hs : s ∈ Icc 0 M.T)
    (hclear : M.aggW ν c s = 0) :
    ∫ x, max (-x.1) 0 ∂ν - M.Krep * s ≤ M.grossW ν c s := by
  have hpwi := integrable_pw hsupp hc hf hs
  have e1 : M.grossW ν c s = ∫ p, max (-M.pw c s p) 0 ∂(M.popP ν) := by
    have e : (fun p => max (M.pw c s p) 0) = fun p => M.pw c s p + max (-M.pw c s p) 0 :=
      funext fun p => max_zero_eq _
    have h0 : ∫ p, M.pw c s p ∂(M.popP ν) = 0 := hclear
    unfold grossW
    rw [e, integral_add hpwi hpwi.neg_part, h0, zero_add]
  have hA : ∀ᵐ p ∂(M.popP ν), M.abar ≤ p.1.1 := (M.ae_popP_of_ae hsupp).mono fun p hp => hp.1
  have hfl : ∀ᵐ p ∂(M.popP ν), max (-p.1.1) 0 - M.Krep * s ≤ max (-M.pw c s p) 0 := by
    filter_upwards [hf, hA] with p hp hAp
    exact debt_repay hc p hAp hs (hp s hs.1).1
  have hai : Integrable (fun p : IState × Path => max (-p.1.1) 0) (M.popP ν) := by
    refine Integrable.of_bound
      (measurable_fst.fst.neg.max measurable_const).aestronglyMeasurable (-M.abar) ?_
    filter_upwards [hA] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by linarith [M.habar])
  have e3 : ∫ p, max (-p.1.1) 0 ∂(M.popP ν) = ∫ x, max (-x.1) 0 ∂ν :=
    integral_popP_fst (M := M) (f := fun x : IState => max (-x.1) 0)
      (measurable_fst.neg.max measurable_const)
  have e2 : ∫ p, (max (-p.1.1) 0 - M.Krep * s) ∂(M.popP ν) = ∫ x, max (-x.1) 0 ∂ν - M.Krep * s := by
    rw [integral_sub hai (integrable_const _), integral_const, probReal_univ, one_smul, e3]
  rw [← e2, e1]
  exact integral_mono_ae (hai.sub (integrable_const _)) hpwi.neg_part hfl

/-! ## Proposition 3 -/

/-- **Proposition 3 (debt overhang) for the optimal plan of the model.** With logarithmic utility,
if `ρ W⁺(0) > Y(0)` or `ρ |a̲| > Y(0)`, bonds in zero net supply do not clear on any initial
interval `[0, t₁]`, `0 < t₁ ≤ T`: aggregate wealth `E a(t)` is not zero at every date. Here
`W⁺(0) = ∫ a⁺ dν` and `Y(0) = ∫ y_j dν`; the mean of `ν` is zero if bonds clear at date zero. -/
theorem proposition3_model_opt (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ = 1)
    (hcond : ∫ x, M.y x.2 ∂ν < M.ρ * ∫ x, max x.1 0 ∂ν ∨ ∫ x, M.y x.2 ∂ν < M.ρ * (-M.abar))
    (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν)
    {t1 : ℝ} (ht1 : 0 < t1) (ht1T : t1 ≤ M.T) :
    ¬ ∀ t ∈ Icc 0 t1, M.aggW ν c t = 0 := by
  intro hclear
  -- bonds clear at date zero: the initial distribution has mean zero
  have hmean0 : ∫ p, p.1.1 ∂(M.popP ν) = 0 := by
    have h0 := hclear 0 ⟨le_rfl, ht1.le⟩
    unfold aggW at h0
    have e : ∀ p, M.pw c 0 p = p.1.1 := fun p => by rw [M.pw_eq]; simp [M.R_zero]
    simp only [e] at h0
    exact h0
  have hmean : ∫ x, x.1 ∂ν = 0 := by
    rw [← integral_popP_fst (M := M) measurable_fst]; exact hmean0
  have hs' : ∀ᵐ x ∂ν, M.abar ≤ x.1 ∧ x.1 ≤ A0 := hsupp
  -- the floor on aggregate consumption near date zero
  obtain ⟨F0, hF0, hfloor⟩ : ∃ F0, ∫ x, M.y x.2 ∂ν < F0 ∧ ∀ ε > 0, ∃ δ > 0,
      ∀ᵐ t, t ∈ Icc 0 δ → F0 - ε ≤ M.aggC ν c t := by
    rcases hcond with h1 | h2
    · refine ⟨M.ρ * ∫ x, max x.1 0 ∂ν, h1, fun ε hε => ?_⟩
      have hL := lemma2_aggregate_model htail hsupp hγ hc hf hJb hopt
      rw [ae_restrict_iff' measurableSet_Icc] at hL
      have hx1 : Integrable (fun x : IState => x.1) ν := by
        refine Integrable.of_bound measurable_fst.aestronglyMeasurable (|M.abar| + |A0|) ?_
        filter_upwards [hs'] with x hx
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [neg_abs_le M.abar, le_abs_self A0, abs_nonneg M.abar,
          abs_nonneg A0, hx.1, hx.2]
      have hneg : ∫ x, max (-x.1) 0 ∂ν = ∫ x, max x.1 0 ∂ν := by
        have e : (fun x : IState => max x.1 0) = fun x => x.1 + max (-x.1) 0 :=
          funext fun x => max_zero_eq x.1
        rw [e, integral_add hx1 hx1.neg_part, hmean, zero_add]
      have hd : 0 < M.ρ * M.Krep + 1 := by
        have := mul_nonneg M.hρ.le M.Krep_nonneg; linarith
      refine ⟨min t1 (ε / (M.ρ * M.Krep + 1)), lt_min ht1 (div_pos hε hd), ?_⟩
      filter_upwards [hL] with t ht htδ
      have ht1' : t ∈ Icc 0 t1 := ⟨htδ.1, le_trans htδ.2 (min_le_left _ _)⟩
      have htT : t ∈ Icc 0 M.T := ⟨htδ.1, le_trans ht1'.2 ht1T⟩
      have hG := grossW_ge hsupp hc hf htT (hclear t ht1')
      rw [hneg] at hG
      have h3 := ht htT
      have hsε : t * (M.ρ * M.Krep + 1) ≤ ε := by
        have := le_trans htδ.2 (min_le_right _ _)
        rwa [le_div_iff₀ hd] at this
      have h4 : M.ρ * (∫ x, max x.1 0 ∂ν - M.Krep * t) ≤ M.ρ * M.grossW ν c t :=
        mul_le_mul_of_nonneg_left hG M.hρ.le
      have h5 : M.ρ * M.Krep * t ≤ ε := by linarith [htδ.1]
      linarith
    · refine ⟨M.ρ * (-M.abar), h2, fun ε hε => ⟨t1, ht1, ?_⟩⟩
      have hL := lemma20_log_aggregate_model htail hsupp hγ hc hf hJb hopt
      rw [ae_restrict_iff' measurableSet_Icc] at hL
      filter_upwards [hL] with t ht htδ
      have h3 := ht ⟨htδ.1, le_trans htδ.2 ht1T⟩
      rw [hclear t htδ] at h3
      linarith
  -- clearing in present value: `∫₀ᵗ e^{-R} E(y - c) = 0`
  have hB := st_cons_bound htail hsupp hc hf hJb hopt
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ,
      D = fun s => ∫ p, (M.y (state p.1.2 s p.2) - c s p) ∂(M.popP ν) := ⟨_, rfl⟩
  have hclearPV : ∀ t ∈ Ioc 0 t1, ∫ s in (0:ℝ)..t, exp (-M.R s) * D s = 0 := by
    intro t ht
    have htT : t ∈ Icc 0 M.T := ⟨ht.1.le, le_trans ht.2 ht1T⟩
    have h := st_aggW hsupp hc hB htT
    have h0 : ∫ p, M.pw c t p ∂(M.popP ν) = 0 := hclear t ⟨ht.1.le, ht.2⟩
    rw [h0, hmean0, zero_add] at h
    rw [hD]
    exact (mul_eq_zero.1 h.symm).resolve_left (exp_pos _).ne'
  -- `E(y - c) = Y - C` at almost every date
  have hDeq : ∀ᵐ s ∂(volume.restrict (Icc 0 M.T)), D s = M.aggY ν s - M.aggC ν c s := by
    filter_upwards [ae_dates_of_ae hB] with s ⟨_, hp⟩
    have hcm : Measurable fun p => c s p := hc.meas.comp (measurable_const.prodMk measurable_id)
    have hci : Integrable (fun p => c s p) (M.popP ν) := by
      refine Integrable.of_bound hcm.aestronglyMeasurable (M.Cbar A0) ?_
      filter_upwards [hp] with p hp'
      rw [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _)]
      exact hp'
    have hyi : Integrable (fun p : IState × Path => M.y (state p.1.2 s p.2)) (M.popP ν) := by
      refine Integrable.of_bound (M.measurable_yPath_pop s).aestronglyMeasurable (M.y true)
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]
      exact M.y_le _
    rw [hD]
    exact integral_sub hyi hci
  -- excess supply is negative near date zero
  obtain ⟨g, hg⟩ : ∃ g, g = (F0 - ∫ x, M.y x.2 ∂ν) / 2 := ⟨_, rfl⟩
  have hgpos : 0 < g := by rw [hg]; linarith
  obtain ⟨δ1, hδ1, hY⟩ := aggY_le_near_zero (M := M) (ν := ν) (half_pos hgpos)
  obtain ⟨δ2, hδ2, hC⟩ := hfloor (g / 2) (half_pos hgpos)
  have hY0 : M.aggY ν 0 = ∫ x, M.y x.2 ∂ν := aggY_zero
  have hgap : ∃ δ > 0, ∀ᵐ s, s ∈ Icc 0 δ → D s ≤ -g := by
    refine ⟨min t1 (min δ1 δ2), lt_min ht1 (lt_min hδ1 hδ2), ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hDeq
    filter_upwards [hDeq, hC] with s h1 h2 hs
    have hsT : s ∈ Icc 0 M.T := ⟨hs.1, le_trans hs.2 (le_trans (min_le_left _ _) ht1T)⟩
    have hs1 : s ∈ Icc 0 δ1 :=
      ⟨hs.1, le_trans hs.2 (le_trans (min_le_right _ _) (min_le_left _ _))⟩
    have hs2 : s ∈ Icc 0 δ2 :=
      ⟨hs.1, le_trans hs.2 (le_trans (min_le_right _ _) (min_le_right _ _))⟩
    rw [h1 hsT]
    have hy := hY s hs1
    have hc2 := h2 hs2
    rw [hY0] at hy
    linarith
  -- integrability of the present value integrand
  have hint : IntervalIntegrable (fun s => exp (-M.R s) * D s) volume 0 t1 := by
    obtain ⟨G, hG⟩ : ∃ G : ℝ → IState × Path → ℝ,
        G = fun s p => exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) := ⟨_, rfl⟩
    have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
      measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
        measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
    have hGm : Measurable (Function.uncurry G) := by
      rw [hG]
      exact (M.continuous_R.measurable.comp measurable_fst).neg.exp.mul
        (((measurable_from_top (f := M.y)).comp hst).sub hc.meas)
    have hbt : ∀ᵐ q ∂((volume.restrict (uIoc 0 t1)).prod (M.popP ν)),
        ‖Function.uncurry G q‖ ≤ exp (M.rhat * M.T) * (M.y true + |M.Cbar A0|) := by
      have h1 := (st_ac_Ioc (M := M) ν ht1.le).ae_le hB
      have h2 : ∀ᵐ q ∂((volume.restrict (uIoc 0 t1)).prod (M.popP ν)), q.1 ∈ uIoc 0 t1 := by
        have hm : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ uIoc 0 t1} :=
          measurable_fst measurableSet_uIoc
        rw [Measure.ae_prod_iff_ae_ae hm]
        filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
        exact ae_of_all _ fun _ => hs
      filter_upwards [h1, h2] with q hq1 hq2
      rw [uIoc_of_le ht1.le] at hq2
      have hqT : q.1 ∈ Icc 0 M.T := ⟨hq2.1.le, le_trans hq2.2 ht1T⟩
      have hcq := hq1 hqT
      have hc0 := hc.nonneg q.1 q.2
      have hexp : exp (-M.R q.1) ≤ exp (M.rhat * M.T) := by
        refine exp_le_exp.mpr (le_trans (M.neg_R_le q.1 hqT.1) ?_)
        exact mul_le_mul_of_nonneg_left hqT.2 M.rhat_nonneg
      rw [hG]
      change ‖exp (-M.R q.1) * (M.y (state q.2.1.2 q.1 q.2.2) - c q.1 q.2)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have hy := M.y_le (state q.2.1.2 q.1 q.2.2)
      have hy0 := M.y_nonneg (state q.2.1.2 q.1 q.2.2)
      have habs : |M.y (state q.2.1.2 q.1 q.2.2) - c q.1 q.2| ≤ M.y true + |M.Cbar A0| := by
        rw [abs_le]; constructor <;> linarith [le_abs_self (M.Cbar A0)]
      exact mul_le_mul hexp habs (abs_nonneg _) (exp_pos _).le
    have hGI : Integrable (Function.uncurry G) ((volume.restrict (uIoc 0 t1)).prod (M.popP ν)) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) t1)) := by
        rw [uIoc_of_le ht1.le]; infer_instance
      exact Integrable.of_bound hGm.aestronglyMeasurable _ hbt
    have h := hGI.integral_prod_left
    rw [intervalIntegrable_iff]
    refine h.congr (ae_of_all _ fun s => ?_)
    simp only [Function.uncurry_apply_pair, hG, hD]
    rw [integral_const_mul]
  have hwc : Continuous fun s => exp (-M.R s) := Real.continuous_exp.comp M.continuous_R.neg
  exact no_clearing_pv (w := fun s => exp (-M.R s)) (D := D) ht1 hgpos hwc
    (fun s => exp_pos _) hint hgap hclearPV

/-- Plans that agree almost everywhere on `[0, T]` have the same aggregate wealth on `[0, T]`. -/
lemma aggW_congr {ν : Measure IState} [IsProbabilityMeasure ν] {c c' : ℝ → IState × Path → ℝ}
    (hc : IsPPlan c) (hc' : IsPPlan c') (h : ∀ᵐ q ∂(M.pmeasT ν), c q.1 q.2 = c' q.1 q.2)
    {t : ℝ} (ht : t ∈ Icc 0 M.T) : M.aggW ν c t = M.aggW ν c' t := by
  have hm : MeasurableSet {q : ℝ × (IState × Path) | c q.1 q.2 = c' q.1 q.2} :=
    measurableSet_eq_fun hc.meas hc'.meas
  have h0 : ∀ᵐ q ∂((volume.restrict (Icc (0:ℝ) M.T)).prod (M.popP ν)),
      c q.1 q.2 = c' q.1 q.2 := by
    unfold pmeasT at h; exact h
  have h1 : ∀ᵐ τ ∂(volume.restrict (Icc (0:ℝ) M.T)), ∀ᵐ p ∂(M.popP ν), c τ p = c' τ p :=
    Measure.ae_ae_of_ae_prod h0
  have h2 : ∀ᵐ p ∂(M.popP ν), ∀ᵐ τ ∂(volume.restrict (Icc (0:ℝ) M.T)), c τ p = c' τ p :=
    (Measure.ae_ae_comm (p := fun τ p => c τ p = c' τ p) hm).1 h1
  have hpw : ∀ p, (∀ᵐ τ ∂(volume.restrict (Icc (0:ℝ) M.T)), c τ p = c' τ p) →
      M.pw c t p = M.pw c' t p := by
    intro p hp
    have hI : ∫ τ in (0:ℝ)..t, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p) =
        ∫ τ in (0:ℝ)..t, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c' τ p) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hp
      filter_upwards [hp] with τ hτ hτ'
      rw [uIoc_of_le ht.1] at hτ'
      rw [hτ ⟨hτ'.1.le, le_trans hτ'.2 ht.2⟩]
    rw [M.pw_eq, M.pw_eq, hI]
  unfold aggW
  exact integral_congr_ae (h2.mono hpw)

/-- **Proposition 3 (debt overhang) for the model.** Let `u = log` and `B = 0`. If gross claims
satisfy `ρ W⁺(0) > Y(0)`, or if `ρ |a̲| > Y(0)`, then no plan that maximizes `J_r` clears the bond
market at every date of `[0, T]`: the model has no equilibrium in the sense of Definition 1, for
any rate path in any band below the debt service ceiling. -/
theorem proposition3_model (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ = 1)
    (hcond : ∫ x, M.y x.2 ∂ν < M.ρ * ∫ x, max x.1 0 ∂ν ∨ ∫ x, M.y x.2 ∂ν < M.ρ * (-M.abar))
    (hc : IsPPlan c) (hf : M.PFeas ν c) (hopt : M.Jr ν c = M.Vr ν) :
    ¬ ∀ t ∈ Icc 0 M.T, M.aggW ν c t = 0 := by
  obtain ⟨c', hc'P, hc'F, hc'V, -, -, -, -, huniq, -⟩ := M.lemma19_ii htail hsupp
  have hc'B : M.JI ν c' ≠ ⊥ := by rw [hc'V]; exact M.VI_ne_bot hsupp
  have heq := huniq c hc hf hopt
  intro hclear
  refine proposition3_model_opt htail hsupp hγ hcond hc'P hc'F hc'B hc'V M.hT le_rfl ?_
  intro t ht
  rw [← aggW_congr hc hc'P heq ht]
  exact hclear t ht

end Model

end MFG.Household
