import MFGExistence.Lemma13
import MFGExistence.Uniqueness

/-!
# Lemma 13 for the rate path, and Theorem 14 for the model

**Lemma 13.** With `a̲ = 0`, let the bond market clear: aggregate wealth `M_r(t) = E a*(t)` equals
the supply `B > 0` at every date of `[0, T]`. Aggregate wealth follows the law of motion
`e^{-R(t)} M_r(t) = M_r(0) + ∫₀ᵗ e^{-R} (Y - C_r)` (`l13_aggW_eq`, Fubini), so clearing gives
`C_r = Y + r B` almost everywhere on `[0, T]` (`l13_aggC_eq_of_clear`). Aggregate income `Y` is
continuous (`l13_continuousAt_aggY`) and aggregate consumption has a continuous version
(`l13_aggC_continuous`), so the rate path has the continuous version `(C̃ - Y)/B`, and the
continuous versions satisfy `C̃(t) = Y(t) + r̃(t) B` at every date of `[0, T]` (`lemma13`).

**Theorem 14.** `IGSModel` states Definition 12 (intertemporal gross substitutes) for the model:
for two models with given primitives whose rate paths are continuous on `[0, T]` (they equal `r∞`
after `T`), with optimal plans and continuous versions `C₁, C₂` of their aggregate consumption, at
every `k ∈ [0, T)` where `φ = R¹ - R²` attains its maximum over `[0, T]`, `C₂(k) ≤ C₁(k)`, strictly
unless the rate paths agree on `[0, T]`. Continuity on `[0, T]` is the continuity of Lemma 13:
equilibrium rates may jump at `T` to `r∞`. `theorem14_model` proves that two equilibria of the
model with the same primitives and the same initial law have the same rate path almost everywhere
on `[0, T]`: Lemma 13 replaces each rate path by its continuous version, which leaves the
household problem unchanged, and the argument of Theorem 14 (`theorem14_uniqueness`) applies to
the continuous versions.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable {M : Model} {ν : Measure IState} {c : ℝ → IState × Path → ℝ} {K : ℝ}

/-! ## Aggregate income -/

variable (M) in
/-- Aggregate income `Y(t) = E y_{j(t)}`. -/
noncomputable def l13_aggY (ν : Measure IState) (t : ℝ) : ℝ :=
  ∫ p, M.y (state p.1.2 t p.2) ∂(M.popP ν)

lemma l13_aggY_mem [IsProbabilityMeasure ν] (t : ℝ) : 0 ≤ M.l13_aggY ν t ∧ M.l13_aggY ν t ≤ M.y true := by
  unfold l13_aggY
  constructor
  · exact integral_nonneg fun p => M.y_nonneg _
  · calc ∫ p, M.y (state p.1.2 t p.2) ∂(M.popP ν) ≤ ∫ _p, M.y true ∂(M.popP ν) :=
          integral_mono_of_nonneg (ae_of_all _ fun p => M.y_nonneg _) (integrable_const _)
            (ae_of_all _ fun p => M.y_le _)
      _ = M.y true := by simp

lemma l13_measurable_aggY [IsProbabilityMeasure ν] : Measurable (M.l13_aggY ν) := by
  have h : Measurable fun q : ℝ × (IState × Path) => M.y (state q.2.1.2 q.1 q.2.2) :=
    (measurable_from_top (f := M.y)).comp l13_measurable_state_dates
  exact (h.stronglyMeasurable.integral_prod_right' (ν := M.popP ν)).measurable

/-- **Aggregate income is continuous**: income switches at a given date with probability zero. -/
lemma l13_continuousAt_aggY [IsProbabilityMeasure ν] {t0 : ℝ} (ht0 : 0 ≤ t0) :
    ContinuousAt (M.l13_aggY ν) t0 := by
  unfold l13_aggY
  refine continuousAt_of_dominated (bound := fun _ => M.y true) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t => ?_
    exact ((measurable_from_top (f := M.y)).comp
      (measurable_bool_dep (f := fun b (p : IState × Path) => state b t p.2) measurable_fst.snd
        (fun b => (measurable_state_path b t).comp measurable_snd))).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
  · filter_upwards [l13_ae_no_switch_at (M := M) (ν := ν) t0, M.lk_ae_nice ν] with p hno hn
    have hloc : ∃ δ > 0, ∀ s, |s - t0| < δ → njumps s p.2 = njumps t0 p.2 := by
      rcases eq_or_lt_of_le ht0 with h0 | h0
      · obtain ⟨δ, hδ, h⟩ := l13_no_switch_start hn
        refine ⟨δ, hδ, fun s hs => ?_⟩
        rw [← h0] at hs ⊢
        rw [h s (by rw [abs_lt] at hs; linarith [hs.2]), h 0 hδ]
      · exact l13_no_switch_near hn h0 hno
    obtain ⟨δ, hδ, h⟩ := hloc
    refine (continuousAt_const (y := M.y (state p.1.2 t0 p.2))).congr ?_
    filter_upwards [Metric.ball_mem_nhds t0 hδ] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    show M.y (state p.1.2 t0 p.2) = M.y (state p.1.2 s p.2)
    unfold state; rw [h s hs]

/-! ## The law of motion of aggregate wealth -/

/-- **The law of motion of aggregate wealth** at prices of date zero, for a plan with
consumption in `[c̲, K]` on `[0, T]`. -/
theorem l13_aggW_eq [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0) (hO : M.L13OptB ν c K)
    {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.aggW ν c t = exp (M.R t) * (∫ p, p.1.1 ∂(M.popP ν) +
      ∫ s in (0:ℝ)..t, exp (-M.R s) * (M.l13_aggY ν s - M.aggC ν c s)) := by
  have hK := hO.K_pos.le
  have ha : Integrable (fun p : IState × Path => p.1.1) (M.popP ν) := by
    refine Integrable.of_bound measurable_fst.fst.aestronglyMeasurable (|M.abar| + |A0|) ?_
    filter_upwards [M.ae_popP_of_ae hsupp] with p hp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le M.abar, le_abs_self A0, hp.1, hp.2, abs_nonneg M.abar,
      abs_nonneg A0]
  -- the integrand at prices of date zero
  obtain ⟨f, hfd⟩ : ∃ f : ℝ → IState × Path → ℝ, f = fun s p =>
      exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) := ⟨_, rfl⟩
  have hfm : Measurable (Function.uncurry f) := by
    rw [hfd]
    have h1 : Measurable fun q : ℝ × (IState × Path) => M.y (state q.2.1.2 q.1 q.2.2) :=
      (measurable_from_top (f := M.y)).comp l13_measurable_state_dates
    exact (M.continuous_R.measurable.neg.exp.comp measurable_fst).mul (h1.sub hO.plan.meas)
  have hfb : ∀ s ∈ Icc 0 M.T, ∀ p, |f s p| ≤ exp (M.rhat * M.T) * (M.y true + K) := by
    intro s hs p
    rw [hfd]; simp only
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have h1 : exp (-M.R s) ≤ exp (M.rhat * M.T) := by
      refine exp_le_exp.mpr ?_
      have := M.neg_R_le s hs.1
      have := mul_le_mul_of_nonneg_left hs.2 M.rhat_nonneg
      linarith
    have h2 : |M.y (state p.1.2 s p.2) - c s p| ≤ M.y true + K := by
      rw [abs_le]; constructor
      · linarith [M.y_nonneg (state p.1.2 s p.2), hO.hi s hs p, M.y_nonneg true]
      · linarith [M.y_le (state p.1.2 s p.2), hO.plan.nonneg s p, hK]
    exact mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le
  -- Fubini on `(0, t] × Ω`
  have hfI : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 t)).prod (M.popP ν)) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (exp (M.rhat * M.T) * (M.y true + K)) ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le
      (hfm.norm) measurable_const)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ae_of_all _ fun p => hfb s ⟨hs.1.le, le_trans hs.2 ht.2⟩ p
  have hswap := integral_integral_swap hfI
  -- each household
  have hpw : ∀ᵐ p ∂(M.popP ν), M.pw c t p = exp (M.R t) * (p.1.1 + ∫ s in Ioc 0 t, f s p) := by
    filter_upwards [hO.feas] with p hp
    rw [M.pw_eq, hfd, intervalIntegral.integral_of_le ht.1]
  have hinner : Integrable (fun p => ∫ s in Ioc 0 t, f s p) (M.popP ν) :=
    hfI.integral_prod_right
  unfold aggW
  rw [integral_congr_ae hpw, integral_const_mul, integral_add ha hinner, ← hswap,
    intervalIntegral.integral_of_le ht.1]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hsT : s ∈ Icc 0 M.T := ⟨hs.1.le, le_trans hs.2 ht.2⟩
  have hi1 : Integrable (fun p : IState × Path => M.y (state p.1.2 s p.2)) (M.popP ν) := by
    refine Integrable.of_bound ((measurable_from_top (f := M.y)).comp
      (measurable_bool_dep (f := fun b (p : IState × Path) => state b s p.2) measurable_fst.snd
        (fun b => (measurable_state_path b s).comp measurable_snd))).aestronglyMeasurable
      (M.y true) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
  have hi2 : Integrable (fun p : IState × Path => c s p) (M.popP ν) := by
    refine Integrable.of_bound (hO.plan.meas.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable K (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hO.plan.nonneg _ _)]; exact hO.hi s hsT p
  rw [hfd]; simp only
  rw [integral_const_mul, integral_sub hi1 hi2]
  rfl

/-! ## Clearing: `C = Y + r B` -/

lemma l13_measurable_aggC [IsProbabilityMeasure ν] (hc : Measurable (Function.uncurry c)) :
    Measurable (M.aggC ν c) :=
  (hc.stronglyMeasurable.integral_prod_right' (ν := M.popP ν)).measurable

lemma l13_aggC_mem [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.l13_clow ≤ M.aggC ν c t ∧ M.aggC ν c t ≤ K := by
  have hi : Integrable (fun p : IState × Path => c t p) (M.popP ν) := by
    refine Integrable.of_bound (hO.plan.meas.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable K (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hO.plan.nonneg _ _)]; exact hO.hi t ht p
  unfold aggC
  constructor
  · calc M.l13_clow = ∫ _p, M.l13_clow ∂(M.popP ν) := by simp
      _ ≤ ∫ p, c t p ∂(M.popP ν) :=
          integral_mono (integrable_const _) hi (fun p => hO.lo t ht p)
  · calc ∫ p, c t p ∂(M.popP ν) ≤ ∫ _p, K ∂(M.popP ν) :=
          integral_mono hi (integrable_const _) (fun p => hO.hi t ht p)
      _ = K := by simp

/-- A measurable function bounded on `[0, T]` is integrable on every `[0, t] ⊆ [0, T]`. -/
lemma l13_intervalIntegrable_of_bdd_on {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ s ∈ Icc 0 M.T, |f s| ≤ C) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    IntervalIntegrable f volume 0 t := by
  have h : IntegrableOn f (Icc 0 M.T) := by
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]; exact hb s hs
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
  exact h.mono_set (Icc_subset_Icc le_rfl ht.2)

/-- **Clearing and the law of motion give `C = Y + r B`** at almost every date of `[0, T]`. -/
theorem l13_aggC_eq_of_clear [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    (hO : M.L13OptB ν c K) {B : ℝ} (hclear : ∀ t ∈ Icc 0 M.T, M.aggW ν c t = B) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → M.aggC ν c t = M.l13_aggY ν t + M.r t * B := by
  have hK := hO.K_pos.le
  have hT0 : (0:ℝ) ∈ Icc 0 M.T := ⟨le_rfl, M.hT.le⟩
  have h0 := l13_aggW_eq hsupp hO hT0
  rw [hclear 0 hT0, M.R_zero, exp_zero, one_mul, intervalIntegral.integral_same, add_zero] at h0
  -- the integrands
  have hEm : Measurable fun s => exp (-M.R s) := M.continuous_R.measurable.neg.exp
  have hEb : ∀ s ∈ Icc 0 M.T, exp (-M.R s) ≤ exp (M.rhat * M.T) := fun s hs =>
    exp_le_exp.mpr (by
      have := M.neg_R_le s hs.1
      have := mul_le_mul_of_nonneg_left hs.2 M.rhat_nonneg
      linarith)
  have hYC : ∀ s ∈ Icc 0 M.T, |M.l13_aggY ν s - M.aggC ν c s| ≤ M.y true + K := by
    intro s hs
    have h1 := l13_aggY_mem (M := M) (ν := ν) s
    have h2 := l13_aggC_mem hO hs
    rw [abs_le]; constructor <;> linarith [l13_clow_pos (M := M)]
  have hf1m : Measurable fun s => exp (-M.R s) * (M.l13_aggY ν s - M.aggC ν c s) :=
    hEm.mul (l13_measurable_aggY.sub (l13_measurable_aggC hO.plan.meas))
  have hf2m : Measurable fun s => M.r s * exp (-M.R s) := M.hr_meas.mul hEm
  have hf1b : ∀ s ∈ Icc 0 M.T, |exp (-M.R s) * (M.l13_aggY ν s - M.aggC ν c s)| ≤
      exp (M.rhat * M.T) * (M.y true + K) := fun s hs => by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hEb s hs) (hYC s hs) (abs_nonneg _) (exp_pos _).le
  have hf2b : ∀ s ∈ Icc 0 M.T, |M.r s * exp (-M.R s)| ≤ M.rhat * exp (M.rhat * M.T) :=
    fun s hs => by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul (M.abs_r_le s) (hEb s hs) (exp_pos _).le M.rhat_nonneg
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → ℝ, g = fun s =>
      exp (-M.R s) * (M.l13_aggY ν s - M.aggC ν c s) + B * (M.r s * exp (-M.R s)) := ⟨_, rfl⟩
  have hgm : Measurable g := by rw [hgd]; exact hf1m.add (hf2m.const_mul B)
  have hgb : ∀ s ∈ Icc 0 M.T, |g s| ≤ exp (M.rhat * M.T) * (M.y true + K) +
      |B| * (M.rhat * exp (M.rhat * M.T)) := fun s hs => by
    rw [hgd]; simp only
    refine le_trans (abs_add_le _ _) (add_le_add (hf1b s hs) ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf2b s hs) (abs_nonneg _)
  have hgI := l13_intervalIntegrable_of_bdd_on (M := M) hgm hgb ⟨M.hT.le, le_rfl⟩
  -- the integral of `g` vanishes on `[0, T]`
  have hG : ∀ t ∈ Icc 0 M.T, ∫ s in (0:ℝ)..t, g s = 0 := by
    intro t ht
    have h1 := l13_aggW_eq hsupp hO ht
    rw [hclear t ht, ← h0] at h1
    have h2 : exp (-M.R t) = 1 - ∫ τ in (0:ℝ)..t, M.r τ * exp (-M.R τ) :=
      exp_neg_integral_eq M.hr_meas M.abs_r_le t
    have hI1 := l13_intervalIntegrable_of_bdd_on (M := M) hf1m hf1b ht
    have hI2 := l13_intervalIntegrable_of_bdd_on (M := M) hf2m hf2b ht
    have e : ∫ s in (0:ℝ)..t, g s = (∫ s in (0:ℝ)..t, exp (-M.R s) *
        (M.l13_aggY ν s - M.aggC ν c s)) + B * ∫ s in (0:ℝ)..t, M.r s * exp (-M.R s) := by
      rw [hgd, intervalIntegral.integral_add hI1 (hI2.const_mul B),
        intervalIntegral.integral_const_mul]
    rw [e]
    have h3 : exp (-M.R t) * exp (M.R t) = 1 := by rw [← exp_add]; simp
    have h4 : exp (-M.R t) * B = exp (-M.R t) * (exp (M.R t) * _) :=
      congrArg (fun x => exp (-M.R t) * x) h1
    rw [← mul_assoc, h3, one_mul, h2] at h4
    linarith
  -- so `g = 0` almost everywhere on `(0, T)`
  have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  have hneT : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ M.T :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
  filter_upwards [hgI.ae_hasDerivAt_integral, hne0, hneT] with t hd ht0 htT htI
  have htI' : t ∈ Ioo 0 M.T :=
    ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0), lt_of_le_of_ne htI.2 htT⟩
  have hd' := hd (by rw [uIcc_of_le M.hT.le]; exact htI) 0
    (by rw [uIcc_of_le M.hT.le]; exact hT0)
  have hzero : HasDerivAt (fun x => ∫ s in (0:ℝ)..x, g s) 0 t := by
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htI'.1 htI'.2] with x hx
    exact hG x ⟨hx.1.le, hx.2.le⟩
  have hg0 := hd'.unique hzero
  rw [hgd] at hg0; simp only at hg0
  have he := exp_pos (-M.R t)
  have : exp (-M.R t) * (M.l13_aggY ν t - M.aggC ν c t + M.r t * B) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h he.ne'
  · linarith

/-! ## Plans equal almost everywhere -/

lemma l13_pw_congr_ae [IsProbabilityMeasure ν] {c c' : ℝ → IState × Path → ℝ} (hf : M.PFeasI ν c)
    (he : ∀ᵐ q ∂(M.pmeasI ν), c' q.1 q.2 = c q.1 q.2) :
    ∀ᵐ p ∂(M.popP ν), ∀ σ, 0 ≤ σ → M.pw c' σ p = M.pw c σ p := by
  have he' := ae_ae_swap (μ := volume.restrict (Ici (0:ℝ))) (ν := M.popP ν)
    (p := fun q => c' q.1 q.2 = c q.1 q.2) he
  filter_upwards [hf, he'] with p hp hep
  intro σ hσ
  rw [ae_restrict_iff' measurableSet_Ici] at hep
  rw [M.pw_eq, M.pw_eq]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hep] with s hs hsI
  rw [uIoc_of_le hσ] at hsI
  rw [hs hsI.1.le]

lemma l13_aggW_congr [IsProbabilityMeasure ν] {c c' : ℝ → IState × Path → ℝ} (hf : M.PFeasI ν c)
    (he : ∀ᵐ q ∂(M.pmeasI ν), c' q.1 q.2 = c q.1 q.2) {t : ℝ} (ht : 0 ≤ t) :
    M.aggW ν c' t = M.aggW ν c t := by
  unfold aggW
  exact integral_congr_ae ((l13_pw_congr_ae hf he).mono fun p hp => hp t ht)

lemma l13_aggC_congr [IsProbabilityMeasure ν] {c c' : ℝ → IState × Path → ℝ}
    (he : ∀ᵐ q ∂(M.pmeasI ν), c' q.1 q.2 = c q.1 q.2) :
    ∀ᵐ t ∂volume, 0 ≤ t → M.aggC ν c' t = M.aggC ν c t := by
  have h := Measure.ae_ae_of_ae_prod (show ∀ᵐ q ∂((volume.restrict (Ici (0:ℝ))).prod
    (M.popP ν)), c' q.1 q.2 = c q.1 q.2 from he)
  rw [ae_restrict_iff' measurableSet_Ici] at h
  filter_upwards [h] with t ht ht0
  unfold aggC
  exact integral_congr_ae (ht ht0)

/-! ## Lemma 13 -/

/-- **Lemma 13 (equilibrium rates are continuous).** With `a̲ = 0`, if bonds clear at every date
of `[0, T]` (aggregate wealth equals the supply `B > 0`), the rate path and aggregate consumption
have versions `r̃` and `C̃` that are continuous on `[0, T]`, and the market clears at every date:
`C̃(t) = Y(t) + r̃(t) B` for every `t ∈ [0, T]`. -/
theorem lemma13 (habar : M.abar = 0) (htail : M.Tail) [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) {B : ℝ} (hB : 0 < B)
    (hclear : ∀ t ∈ Icc 0 M.T, M.aggW ν c t = B) :
    ∃ rt C : ℝ → ℝ, ContinuousOn rt (Icc 0 M.T) ∧ ContinuousOn C (Icc 0 M.T) ∧
      (∀ᵐ t ∂volume, t ∈ Icc 0 M.T → rt t = M.r t) ∧
      (∀ᵐ t ∂volume, t ∈ Icc 0 M.T → C t = M.aggC ν c t) ∧
      ∀ t ∈ Icc 0 M.T, C t = M.l13_aggY ν t + rt t * B := by
  obtain ⟨C, hCc, hCae⟩ := l13_aggC_continuous habar htail hsupp hc hf hJb hopt
  have hO := l13_clampC_optB htail hsupp hc hf hJb hopt
  have he := l13_clampC_ae_eq htail hsupp hc hf hJb hopt
  have hclear' : ∀ t ∈ Icc 0 M.T, M.aggW ν (M.l13_clampC A0 c) t = B := fun t ht => by
    rw [l13_aggW_congr hf he ht.1]; exact hclear t ht
  have hCY := l13_aggC_eq_of_clear hsupp hO hclear'
  have hCe := l13_aggC_congr (ν := ν) he
  have hYc : ContinuousOn (M.l13_aggY ν) (Icc 0 M.T) := fun t ht =>
    (l13_continuousAt_aggY ht.1).continuousWithinAt
  refine ⟨fun t => (C t - M.l13_aggY ν t) / B, C, (hCc.sub hYc).div_const B, hCc, ?_, hCae, ?_⟩
  · filter_upwards [hCae, hCY, hCe] with t h1 h2 h3 ht
    rw [h1 ht, ← h3 ht.1, h2 ht]
    field_simp
    ring
  · intro t ht
    field_simp
    ring

/-! ## Continuous versions -/

/-- Two functions continuous on `[0, T]` that agree almost everywhere on `[0, T]` agree on
`[0, T]`. -/
lemma l13_eqOn_of_ae_eq {f g : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (h : ∀ᵐ t ∂volume, t ∈ Icc 0 T → f t = g t) :
    ∀ t ∈ Icc 0 T, f t = g t := by
  intro t ht
  by_contra hne
  have hc : ContinuousWithinAt (fun s => f s - g s) (Icc 0 T) t := (hf.sub hg) t ht
  have hpos : 0 < |f t - g t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc (|f t - g t|) hpos
  obtain ⟨a, ha⟩ : ∃ a, a = max (t - δ) 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = min (t + δ) T := ⟨_, rfl⟩
  have hab : a < b := by
    rw [ha, hb]
    exact max_lt (lt_min (by linarith) (by linarith [ht.2])) (lt_min (by linarith [ht.1]) hT)
  have hvol : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by rw [Real.volume_Ioo]; simp [hab]
  have hall : ∀ᵐ s ∂(volume.restrict (Ioo a b)), s ∈ Ioo a b ∧ (s ∈ Icc 0 T → f s = g s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h] with s h1 h2
    exact ⟨h1, h2⟩
  have hne' : (ae (volume.restrict (Ioo a b))).NeBot :=
    ae_neBot.mpr (fun h0 => hvol (Measure.restrict_eq_zero.mp h0))
  obtain ⟨s, hs, hfg⟩ := hall.exists
  have h1 : t - δ ≤ a := by rw [ha]; exact le_max_left _ _
  have h2 : 0 ≤ a := by rw [ha]; exact le_max_right _ _
  have h3 : b ≤ t + δ := by rw [hb]; exact min_le_left _ _
  have h4 : b ≤ T := by rw [hb]; exact min_le_right _ _
  have hsT : s ∈ Icc 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have := hδ' hsT (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  rw [Real.dist_eq, hfg hsT, sub_self, zero_sub, abs_neg] at this
  exact lt_irrefl _ this

/-! ## Models with the same primitives and returns -/

section SameR

variable {M1 M2 : Model}

lemma l13_pw_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (c : ℝ → IState × Path → ℝ) (σ : ℝ) (p : IState × Path) : M1.pw c σ p = M2.pw c σ p := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rw [pw_eq, pw_eq]
  simp only [hR]

lemma l13_pfeasI_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (ν : Measure IState) (c : ℝ → IState × Path → ℝ) : M1.PFeasI ν c ↔ M2.PFeasI ν c := by
  have habar : M1.abar = M2.abar := by rw [show M1.abar = M1.toPrimitives.abar from rfl, h]
  unfold PFeasI
  rw [st_popP_congr h ν, habar]
  simp only [l13_pw_congrR h hR]

lemma l13_VI_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (ν : Measure IState) : M1.VI ν = M2.VI ν := by
  unfold VI
  simp_rw [l13_pfeasI_congrR h hR ν, st_JI_congr h ν]

lemma l13_aggW_congrR (h : M1.toPrimitives = M2.toPrimitives) (hR : ∀ t, M1.R t = M2.R t)
    (ν : Measure IState) (c : ℝ → IState × Path → ℝ) (t : ℝ) :
    M1.aggW ν c t = M2.aggW ν c t := by
  unfold aggW
  rw [st_popP_congr h ν]
  simp only [l13_pw_congrR h hR]

lemma l13_aggC_congrP (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState)
    (c : ℝ → IState × Path → ℝ) (t : ℝ) : M1.aggC ν c t = M2.aggC ν c t := by
  unfold aggC; rw [st_popP_congr h ν]

end SameR

variable (M) in
/-- The model with the rate path replaced on `[0, T]` by a function `r̃` with values in the band
that is continuous on `[0, T]` (extended continuously, for measurability). -/
noncomputable def l13_withRate (rt : ℝ → ℝ) (hc : ContinuousOn rt (Icc 0 M.T))
    (hb : ∀ t ∈ Icc 0 M.T, M.rlo ≤ rt t ∧ rt t ≤ M.rhi) : Model where
  toPrimitives := M.toPrimitives
  r := fun t => if t ∈ Icc 0 M.T then rt (max 0 (min t M.T)) else M.r t
  hr_meas := by
    have hcont : Continuous fun t => rt (max 0 (min t M.T)) :=
      hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        (fun t => ⟨le_max_left _ _, max_le M.hT.le (min_le_right _ _)⟩)
    exact Measurable.ite measurableSet_Icc hcont.measurable M.hr_meas
  hr_lo := fun t => by
    split_ifs with ht
    · have e : max 0 (min t M.T) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
      rw [e]; exact (hb t ht).1
    · exact M.hr_lo t
  hr_hi := fun t => by
    split_ifs with ht
    · have e : max 0 (min t M.T) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
      rw [e]; exact (hb t ht).2
    · exact M.hr_hi t

section WithRate

variable {rt : ℝ → ℝ} {hc : ContinuousOn rt (Icc 0 M.T)}
  {hb : ∀ t ∈ Icc 0 M.T, M.rlo ≤ rt t ∧ rt t ≤ M.rhi}

lemma l13_withRate_prim : (M.l13_withRate rt hc hb).toPrimitives = M.toPrimitives := rfl

lemma l13_withRate_r_of_mem {t : ℝ} (ht : t ∈ Icc 0 M.T) : (M.l13_withRate rt hc hb).r t = rt t := by
  show (if t ∈ Icc 0 M.T then rt (max 0 (min t M.T)) else M.r t) = rt t
  simp only [ht, ↓reduceIte, min_eq_left ht.2, max_eq_right ht.1]

lemma l13_withRate_r_of_not_mem {t : ℝ} (ht : t ∉ Icc 0 M.T) : (M.l13_withRate rt hc hb).r t = M.r t := by
  show (if t ∈ Icc 0 M.T then rt (max 0 (min t M.T)) else M.r t) = M.r t
  simp only [ht, ↓reduceIte]

lemma l13_withRate_tail (htail : M.Tail) : (M.l13_withRate rt hc hb).Tail := fun s hs => by
  have hs' : M.T < s := hs
  rw [l13_withRate_r_of_not_mem (M := M) (rt := rt) (hc := hc) (hb := hb)
    (fun h => absurd h.2 (not_le.mpr hs'))]
  exact htail s hs'

lemma l13_withRate_continuousOn : ContinuousOn (M.l13_withRate rt hc hb).r (Icc 0 M.T) :=
  hc.congr fun t ht => l13_withRate_r_of_mem (M := M) (rt := rt) (hc := hc) (hb := hb) ht

lemma l13_withRate_R (hae : ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → rt t = M.r t) (t : ℝ) :
    (M.l13_withRate rt hc hb).R t = M.R t := by
  unfold R
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with s hs _
  by_cases hsT : s ∈ Icc 0 M.T
  · rw [l13_withRate_r_of_mem (M := M) (rt := rt) (hc := hc) (hb := hb) hsT, hs hsT]
  · rw [l13_withRate_r_of_not_mem (M := M) (rt := rt) (hc := hc) (hb := hb) hsT]

end WithRate

/-! ## Theorem 14 -/

/-- At a maximum of `φ = R¹ - R²` over `[0, T]` at `k ∈ [0, T)`, with rates continuous on
`[0, T]`, `r¹(k) ≤ r²(k)`. -/
lemma l13_rate_le_of_maxOn {r1 r2 : ℝ → ℝ} {T k : ℝ} (hk : k ∈ Ico 0 T)
    (h1 : ContinuousOn r1 (Icc 0 T)) (h2 : ContinuousOn r2 (Icc 0 T))
    (hmax : IsMaxOn (MFG.phiR r1 r2) (Icc 0 T) k) : r1 k ≤ r2 k := by
  by_contra h
  push Not at h
  have hc : ContinuousWithinAt (fun s => r1 s - r2 s) (Icc 0 T) k := (h1.sub h2) k ⟨hk.1, hk.2.le⟩
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨η, hη, hη'⟩ := hc ((r1 k - r2 k) / 2) (by linarith)
  obtain ⟨x, hx⟩ : ∃ x, x = min (k + η / 2) T := ⟨_, rfl⟩
  have hkx : k < x := by rw [hx]; exact lt_min (by linarith) hk.2
  have hxT : x ≤ T := by rw [hx]; exact min_le_right _ _
  have hxk : x ≤ k + η / 2 := by rw [hx]; exact min_le_left _ _
  have hint : ∀ u v, 0 ≤ u → u ≤ v → v ≤ T →
      IntervalIntegrable (fun s => r1 s - r2 s) volume u v := fun u v hu huv hv =>
    ((h1.sub h2).mono (by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv)).intervalIntegrable
  have hlow : ∫ s in k..x, (r1 k - r2 k) / 2 ≤ ∫ s in k..x, (r1 s - r2 s) := by
    refine intervalIntegral.integral_mono_on hkx.le intervalIntegrable_const
      (hint k x hk.1 hkx.le hxT) (fun s hs => ?_)
    have := hη' (show s ∈ Icc 0 T from ⟨le_trans hk.1 hs.1, le_trans hs.2 hxT⟩) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hφ : MFG.phiR r1 r2 x - MFG.phiR r1 r2 k = ∫ s in k..x, (r1 s - r2 s) := by
    unfold MFG.phiR
    rw [intervalIntegral.integral_interval_sub_left (hint 0 x le_rfl (by linarith [hk.1]) hxT)
      (hint 0 k le_rfl hk.1 hk.2.le)]
  have hm := hmax (show x ∈ Icc 0 T from ⟨by linarith [hk.1], hxT⟩)
  simp only [mem_ofPred_eq] at hm
  nlinarith

/-- **Theorem 14 with rates continuous on `[0, T]`.** If two rate paths, continuous on `[0, T]`,
clear the market at every date of `[0, T]` and aggregate consumption satisfies intertemporal gross
substitutes for this pair in both orders, the paths agree on `[0, T]`. -/
theorem theorem14_on {T B : ℝ} (hT : 0 < T) (hB : 0 < B) {r1 r2 C1 C2 Y : ℝ → ℝ}
    (hr1 : ContinuousOn r1 (Icc 0 T)) (hr2 : ContinuousOn r2 (Icc 0 T))
    (clear1 : ∀ t ∈ Icc 0 T, C1 t = Y t + r1 t * B)
    (clear2 : ∀ t ∈ Icc 0 T, C2 t = Y t + r2 t * B)
    (igs12 : ∀ k ∈ Ico 0 T, IsMaxOn (MFG.phiR r1 r2) (Icc 0 T) k →
      (¬ ∀ t ∈ Icc 0 T, r1 t = r2 t) → C2 k < C1 k)
    (igs21 : ∀ k ∈ Ico 0 T, IsMaxOn (MFG.phiR r2 r1) (Icc 0 T) k →
      (¬ ∀ t ∈ Icc 0 T, r2 t = r1 t) → C1 k < C2 k) :
    ∀ t ∈ Icc 0 T, r1 t = r2 t := by
  by_contra hne
  have hne' : ¬ ∀ t ∈ Icc 0 T, r2 t = r1 t := fun h => hne fun t ht => (h t ht).symm
  have hcont : ∀ ra rb : ℝ → ℝ, ContinuousOn ra (Icc 0 T) → ContinuousOn rb (Icc 0 T) →
      ContinuousOn (MFG.phiR ra rb) (Icc 0 T) := by
    intro ra rb ha hb
    have hI : IntegrableOn (fun s => ra s - rb s) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact (ha.sub hb).integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    rw [uIcc_of_le hT.le] at this
    exact this
  have hswap : ∀ t, MFG.phiR r2 r1 t = - MFG.phiR r1 r2 t := by
    intro t; unfold MFG.phiR
    rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
  have key12 : ∀ k ∈ Ico 0 T, IsMaxOn (MFG.phiR r1 r2) (Icc 0 T) k → False := by
    intro k hk hmax
    have hr := l13_rate_le_of_maxOn hk hr1 hr2 hmax
    have hlt := igs12 k hk hmax hne
    rw [clear1 k ⟨hk.1, hk.2.le⟩, clear2 k ⟨hk.1, hk.2.le⟩] at hlt
    nlinarith
  have key21 : ∀ k ∈ Ico 0 T, IsMaxOn (MFG.phiR r2 r1) (Icc 0 T) k → False := by
    intro k hk hmax
    have hr := l13_rate_le_of_maxOn hk hr2 hr1 hmax
    have hlt := igs21 k hk hmax hne'
    rw [clear1 k ⟨hk.1, hk.2.le⟩, clear2 k ⟨hk.1, hk.2.le⟩] at hlt
    nlinarith
  obtain ⟨k, hkI, hkmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    (hcont r1 r2 hr1 hr2)
  rcases eq_or_lt_of_le hkI.2 with hkT | hkT
  · by_cases hearly : ∃ k' ∈ Ico 0 T, IsMaxOn (MFG.phiR r1 r2) (Icc 0 T) k'
    · obtain ⟨k', hk', hmax'⟩ := hearly
      exact key12 k' hk' hmax'
    · have hφ0 : MFG.phiR r1 r2 0 = 0 := by simp [MFG.phiR]
      have hT0 : MFG.phiR r1 r2 0 < MFG.phiR r1 r2 T := by
        have h0k : MFG.phiR r1 r2 0 ≤ MFG.phiR r1 r2 k := hkmax ⟨le_refl 0, hT.le⟩
        rcases h0k.lt_or_eq with h | h
        · rwa [hkT] at h
        · refine absurd ⟨0, ⟨le_refl 0, hT⟩, ?_⟩ hearly
          intro x hx
          have hx' : MFG.phiR r1 r2 x ≤ MFG.phiR r1 r2 k := hkmax hx
          show MFG.phiR r1 r2 x ≤ MFG.phiR r1 r2 0
          rw [h]; exact hx'
      obtain ⟨k', hk'I, hk'min⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr hT.le) (hcont r1 r2 hr1 hr2)
      have hk'T : k' < T := by
        rcases eq_or_lt_of_le hk'I.2 with h | h
        · have := hk'min (show (0:ℝ) ∈ Icc 0 T from ⟨le_refl 0, hT.le⟩)
          rw [h] at this; simp only [mem_ofPred_eq] at this; linarith
        · exact h
      have hmax' : IsMaxOn (MFG.phiR r2 r1) (Icc 0 T) k' := by
        intro x hx
        simp only [mem_ofPred_eq, hswap]
        have := hk'min hx; simp only [mem_ofPred_eq] at this; linarith
      exact key21 k' ⟨hk'I.1, hk'T⟩ hmax'
  · exact key12 k ⟨hkI.1, hkT⟩ hkmax

/-- **Definition 12 (intertemporal gross substitutes), for the model.** For two models with the
primitives `P` (`a̲`, income, preferences, `r∞`, the band) whose rate paths are continuous on
`[0, T]` and equal `r∞` after `T`, with optimal plans from the initial law `ν` and continuous
versions `C₁, C₂` of their aggregate consumption on `[0, T]`, at every `k ∈ [0, T)` at which
`φ = R¹ - R²` attains its maximum over `[0, T]`, `C₂(k) ≤ C₁(k)`, with strict inequality unless
the rate paths agree on `[0, T]`. -/
def IGSModel (P : Primitives) (ν : Measure IState) : Prop :=
  ∀ M1 M2 : Model, M1.toPrimitives = P → M2.toPrimitives = P → M1.Tail → M2.Tail →
    ContinuousOn M1.r (Icc 0 P.T) → ContinuousOn M2.r (Icc 0 P.T) →
    ∀ c1 c2 : ℝ → IState × Path → ℝ,
      IsPPlan c1 → M1.PFeasI ν c1 → M1.JI ν c1 ≠ ⊥ → M1.JI ν c1 = M1.VI ν →
      IsPPlan c2 → M2.PFeasI ν c2 → M2.JI ν c2 ≠ ⊥ → M2.JI ν c2 = M2.VI ν →
    ∀ C1 C2 : ℝ → ℝ, ContinuousOn C1 (Icc 0 P.T) → ContinuousOn C2 (Icc 0 P.T) →
      (∀ᵐ t ∂volume, t ∈ Icc 0 P.T → C1 t = M1.aggC ν c1 t) →
      (∀ᵐ t ∂volume, t ∈ Icc 0 P.T → C2 t = M2.aggC ν c2 t) →
    ∀ k ∈ Ico 0 P.T, IsMaxOn (MFG.phiR M1.r M2.r) (Icc 0 P.T) k →
      C2 k ≤ C1 k ∧ ((¬ ∀ t ∈ Icc 0 P.T, M1.r t = M2.r t) → C2 k < C1 k)

lemma l13_aggY_congrP {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState)
    (t : ℝ) : M1.l13_aggY ν t = M2.l13_aggY ν t := by
  have hy : M1.y = M2.y := by rw [show M1.y = M1.toPrimitives.y from rfl, h]
  unfold l13_aggY; rw [st_popP_congr h ν, hy]

/-- A version of the rate path in the band: the continuous version of Lemma 13 takes values in
the band on `[0, T]`. -/
lemma l13_mem_band_of_version {M : Model} {rt : ℝ → ℝ} (hc : ContinuousOn rt (Icc 0 M.T))
    (hae : ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → rt t = M.r t) :
    ∀ t ∈ Icc 0 M.T, M.rlo ≤ rt t ∧ rt t ≤ M.rhi := by
  have hband : M.rlo ≤ M.rhi := le_trans M.hlo M.hhi
  have hc' : ContinuousOn (fun t => max M.rlo (min M.rhi (rt t))) (Icc 0 M.T) :=
    ContinuousOn.sup continuousOn_const (ContinuousOn.inf continuousOn_const hc)
  have hae' : ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → max M.rlo (min M.rhi (rt t)) = rt t := by
    filter_upwards [hae] with t ht htI
    rw [ht htI, min_eq_right (M.hr_hi t), max_eq_right (M.hr_lo t)]
  have heq := l13_eqOn_of_ae_eq M.hT hc' hc hae'
  intro t ht
  rw [← heq t ht]
  exact ⟨le_max_left _ _, max_le hband (min_le_left _ _)⟩

/-- **Theorem 14 (uniqueness), for the model.** With `a̲ = 0`, let two models with the same
primitives and tail `r∞` after `T`, and optimal plans from the same initial law, be equilibria:
bonds clear at every date of `[0, T]`, with supply `B > 0`. If aggregate consumption satisfies
intertemporal gross substitutes (`IGSModel`), the two rate paths agree almost everywhere on
`[0, T]`. Lemma 13 is proved, not assumed: it replaces each rate path by its continuous version,
which leaves the household problem unchanged, and the argument of Theorem 14 applies. -/
theorem theorem14_model {P : Primitives} (habar : P.abar = 0) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (igs : IGSModel P ν) {M1 M2 : Model}
    (h1 : M1.toPrimitives = P) (h2 : M2.toPrimitives = P) (ht1 : M1.Tail) (ht2 : M2.Tail)
    (hsupp : M1.Supp ν A0) {c1 c2 : ℝ → IState × Path → ℝ}
    (hc1 : IsPPlan c1) (hf1 : M1.PFeasI ν c1) (hb1 : M1.JI ν c1 ≠ ⊥) (ho1 : M1.JI ν c1 = M1.VI ν)
    (hc2 : IsPPlan c2) (hf2 : M2.PFeasI ν c2) (hb2 : M2.JI ν c2 ≠ ⊥) (ho2 : M2.JI ν c2 = M2.VI ν)
    {B : ℝ} (hB : 0 < B) (hcl1 : ∀ t ∈ Icc 0 P.T, M1.aggW ν c1 t = B)
    (hcl2 : ∀ t ∈ Icc 0 P.T, M2.aggW ν c2 t = B) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 P.T → M1.r t = M2.r t := by
  subst h1
  have h12 : M1.toPrimitives = M2.toPrimitives := h2.symm
  have habar1 : M1.abar = 0 := habar
  have habar2 : M2.abar = 0 := by rw [show M2.abar = M2.toPrimitives.abar from rfl, h2]; exact habar
  have hT2 : M2.T = M1.T := by rw [show M2.T = M2.toPrimitives.T from rfl, h2]
  have hsupp2 : M2.Supp ν A0 := st_Supp_congr h12 hsupp
  obtain ⟨rt1, C1, hrt1c, hC1c, hrt1ae, hC1ae, hcl1'⟩ :=
    lemma13 habar1 ht1 hsupp hc1 hf1 hb1 ho1 hB hcl1
  obtain ⟨rt2, C2, hrt2c, hC2c, hrt2ae, hC2ae, hcl2'⟩ :=
    lemma13 habar2 ht2 hsupp2 hc2 hf2 hb2 ho2 hB (by rw [hT2]; exact hcl2)
  rw [hT2] at hrt2c hC2c hrt2ae hC2ae hcl2'
  have hY : ∀ t, M2.l13_aggY ν t = M1.l13_aggY ν t := fun t => l13_aggY_congrP h12.symm ν t
  simp only [hY] at hcl2'
  -- the models with the continuous rate paths
  have hb1' := l13_mem_band_of_version hrt1c hrt1ae
  have hb2' : ∀ t ∈ Icc 0 M2.T, M2.rlo ≤ rt2 t ∧ rt2 t ≤ M2.rhi :=
    l13_mem_band_of_version (by rw [hT2]; exact hrt2c) (by rw [hT2]; exact hrt2ae)
  obtain ⟨N1, hN1⟩ : ∃ N, N = M1.l13_withRate rt1 hrt1c hb1' := ⟨_, rfl⟩
  obtain ⟨N2, hN2⟩ : ∃ N, N = M2.l13_withRate rt2 (by rw [hT2]; exact hrt2c) hb2' := ⟨_, rfl⟩
  have hp1 : N1.toPrimitives = M1.toPrimitives := by rw [hN1]; rfl
  have hp2 : N2.toPrimitives = M1.toPrimitives := by rw [hN2]; exact h2
  have hR1 : ∀ t, N1.R t = M1.R t := fun t => by rw [hN1]; exact l13_withRate_R hrt1ae t
  have hR2 : ∀ t, N2.R t = M2.R t := fun t => by
    rw [hN2]; exact l13_withRate_R (by rw [hT2]; exact hrt2ae) t
  have hNt1 : N1.Tail := by rw [hN1]; exact l13_withRate_tail ht1
  have hNt2 : N2.Tail := by rw [hN2]; exact l13_withRate_tail ht2
  have hNr1 : ∀ t ∈ Icc 0 M1.T, N1.r t = rt1 t := fun t ht => by
    rw [hN1]; exact l13_withRate_r_of_mem ht
  have hNr2 : ∀ t ∈ Icc 0 M1.T, N2.r t = rt2 t := fun t ht => by
    rw [hN2]; exact l13_withRate_r_of_mem (by rw [hT2]; exact ht)
  have hNc1 : ContinuousOn N1.r (Icc 0 M1.T) := hrt1c.congr fun t ht => hNr1 t ht
  have hNc2 : ContinuousOn N2.r (Icc 0 M1.T) := hrt2c.congr fun t ht => hNr2 t ht
  -- the plans are optimal for the new models
  have hfN1 : N1.PFeasI ν c1 := (l13_pfeasI_congrR hp1 hR1 ν c1).mpr hf1
  have hfN2 : N2.PFeasI ν c2 := (l13_pfeasI_congrR (hp2.trans h12) hR2 ν c2).mpr hf2
  have hJN1 : N1.JI ν c1 = M1.JI ν c1 := st_JI_congr hp1 ν c1
  have hJN2 : N2.JI ν c2 = M2.JI ν c2 := st_JI_congr (hp2.trans h12) ν c2
  have hVN1 : N1.VI ν = M1.VI ν := l13_VI_congrR hp1 hR1 ν
  have hVN2 : N2.VI ν = M2.VI ν := l13_VI_congrR (hp2.trans h12) hR2 ν
  have hbN1 : N1.JI ν c1 ≠ ⊥ := by rw [hJN1]; exact hb1
  have hbN2 : N2.JI ν c2 ≠ ⊥ := by rw [hJN2]; exact hb2
  have hoN1 : N1.JI ν c1 = N1.VI ν := by rw [hJN1, hVN1]; exact ho1
  have hoN2 : N2.JI ν c2 = N2.VI ν := by rw [hJN2, hVN2]; exact ho2
  have hC1N : ∀ᵐ t ∂volume, t ∈ Icc 0 M1.T → C1 t = N1.aggC ν c1 t := by
    filter_upwards [hC1ae] with t ht htI; rw [ht htI, l13_aggC_congrP hp1]
  have hC2N : ∀ᵐ t ∂volume, t ∈ Icc 0 M1.T → C2 t = N2.aggC ν c2 t := by
    filter_upwards [hC2ae] with t ht htI; rw [ht htI, l13_aggC_congrP (hp2.trans h12)]
  -- Theorem 14 for the continuous rate paths
  have heq := theorem14_on (r1 := N1.r) (r2 := N2.r) (C1 := C1) (C2 := C2) (Y := M1.l13_aggY ν)
    M1.hT hB hNc1 hNc2
    (fun t ht => by rw [hNr1 t ht]; exact hcl1' t ht)
    (fun t ht => by rw [hNr2 t ht]; exact hcl2' t ht)
    (fun k hk hmax hne => (igs N1 N2 hp1 hp2 hNt1 hNt2 hNc1 hNc2 c1 c2 hc1 hfN1 hbN1 hoN1
      hc2 hfN2 hbN2 hoN2 C1 C2 hC1c hC2c hC1N hC2N k hk hmax).2 hne)
    (fun k hk hmax hne => (igs N2 N1 hp2 hp1 hNt2 hNt1 hNc2 hNc1 c2 c1 hc2 hfN2 hbN2 hoN2
      hc1 hfN1 hbN1 hoN1 C2 C1 hC2c hC1c hC2N hC1N k hk hmax).2 hne)
  filter_upwards [hrt1ae, hrt2ae] with t ht1' ht2' htI
  rw [← ht1' htI, ← ht2' htI, ← hNr1 t htI, ← hNr2 t htI]
  exact heq t htI

end Model

end MFG.Household
