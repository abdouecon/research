import MFGExistence.Theorem17Limit
import MFGExistence.Prop11iFeedPop
import MFGExistence.Prop11iiiPath
import MFGExistence.Prop11iii
import MFGExistence.Lemma19

/-!
# Theorem 17, Step 1: the two economies reach `t₀` with the same distribution

Two economies with the same primitives, the same initial law and the same rate path up to `t₀`:
at every date `t ≤ t₀`, the consumption function of the second is below that of the first
(Proposition 16), so households of the second economy save more. Path by path, with
`d = a² - a¹`, at almost every date at which `d < 0` the first household is above the limit and
consumes `c_j(a¹, t; r¹)`, while the second consumes `c_j(a², t; r²) ≤ c_j(a², t; r¹) ≤
c_j(a¹, t; r¹)` above the limit, and its income `y_j ≤ c_j(a¹, t; r²) ≤ c_j(a¹, t; r¹)` at the limit
(`limit_foc`). So `ḋ ≥ r d` there, and Grönwall's inequality on `d⁻` gives `a² ≥ a¹` on `[0, t₀]`
(`nonneg_of_deriv_ge`). Bonds clear in both economies, so `E a¹(t) = E a²(t) = B` at every date,
and wealth agrees path by path on `[0, t₀]` (`step1_wealth_eq`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal

/-! ## Grönwall's inequality for the negative part -/

/-- **Grönwall's inequality for the negative part.** If `d` is absolutely continuous on
`[0, t₁]` with `d 0 ≥ 0`, and at almost every date of `(0, t₁)` at which `d < 0` it is
differentiable with derivative at least `L d`, then `d ≥ 0` on `[0, t₁]`. -/
lemma nonneg_of_deriv_ge {d : ℝ → ℝ} {t1 L : ℝ} (ht1 : 0 ≤ t1)
    (hac : AbsolutelyContinuousOnInterval d 0 t1) (h0 : 0 ≤ d 0)
    (hder : ∀ᵐ σ, σ ∈ Ioo 0 t1 → d σ < 0 → ∃ d', HasDerivAt d d' σ ∧ L * d σ ≤ d') :
    ∀ σ ∈ Icc 0 t1, 0 ≤ d σ := by
  set D : ℝ → ℝ := fun σ => max (-d σ) 0 with hDdef
  set E : ℝ → ℝ := fun σ => exp (-(L * σ)) * D σ with hEdef
  have hD0 : ∀ σ, 0 ≤ D σ := fun σ => le_max_right _ _
  have hE0 : ∀ σ, 0 ≤ E σ := fun σ => mul_nonneg (exp_pos _).le (hD0 σ)
  have hlip : LipschitzWith 1 (fun x : ℝ => max (-x) 0) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have := abs_max_sub_max_le_max (-x) 0 (-y) 0
    simp only [sub_self, abs_zero] at this
    calc |max (-x) 0 - max (-y) 0| ≤ max |-x - -y| 0 := this
      _ = |x - y| := by rw [max_eq_left (abs_nonneg _)]; rw [show -x - -y = -(x - y) by ring,
          abs_neg]
  have hDac : AbsolutelyContinuousOnInterval D 0 t1 := hlip.comp_absolutelyContinuousOnInterval hac
  have hexpac : AbsolutelyContinuousOnInterval (fun σ : ℝ => exp (-(L * σ))) 0 t1 := by
    have hc : ContDiff ℝ 1 (fun σ : ℝ => exp (-(L * σ))) :=
      (contDiff_const.mul contDiff_id).neg.exp
    exact hc.contDiffOn.absolutelyContinuousOnInterval
  have hEac : AbsolutelyContinuousOnInterval E 0 t1 := hexpac.fun_mul hDac
  -- the derivative of `E` is nonpositive almost everywhere on `(0, t₁)`
  have hEd : ∀ᵐ σ, σ ∈ Ioo 0 t1 → deriv E σ ≤ 0 := by
    filter_upwards [hder] with σ hσ hσI
    by_cases hneg : d σ < 0
    · obtain ⟨d', hd', hLd⟩ := hσ hσI hneg
      have hnear : ∀ᶠ x in 𝓝 σ, D x = -d x := by
        filter_upwards [hd'.continuousAt.eventually (gt_mem_nhds hneg)] with x hx
        simp only [hDdef]; rw [max_eq_left (by linarith)]
      have hDd : HasDerivAt D (-d') σ := hd'.neg.congr_of_eventuallyEq hnear
      have hexpd : HasDerivAt (fun σ : ℝ => exp (-(L * σ))) (exp (-(L * σ)) * (-(L * 1))) σ :=
        (((hasDerivAt_id σ).const_mul L).neg).exp
      have hEd' : HasDerivAt E (exp (-(L * σ)) * (-(L * 1)) * D σ + exp (-(L * σ)) * -d') σ :=
        hexpd.mul hDd
      rw [hEd'.deriv]
      have hDσ : D σ = -d σ := by simp only [hDdef]; rw [max_eq_left (by linarith)]
      rw [hDσ]
      have he := exp_pos (-(L * σ))
      have : exp (-(L * σ)) * (-(L * 1)) * -d σ + exp (-(L * σ)) * -d' =
          exp (-(L * σ)) * (L * d σ - d') := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)
    · push Not at hneg
      have hDσ : D σ = 0 := by simp only [hDdef]; rw [max_eq_right (by linarith)]
      have hmin : IsLocalMin E σ := by
        refine Eventually.of_forall fun x => ?_
        show E σ ≤ E x
        simp only [hEdef, hDσ, mul_zero]; exact hE0 x
      rw [hmin.deriv_eq_zero]
  intro σ hσ
  have hEσ : E σ ≤ 0 := by
    have hac' := hEac.mono (show uIcc 0 σ ⊆ uIcc 0 t1 by
      rw [uIcc_of_le hσ.1, uIcc_of_le ht1]; exact Icc_subset_Icc le_rfl hσ.2)
    have hftc := hac'.integral_deriv_eq_sub
    have hE00 : E 0 = 0 := by
      simp only [hEdef, hDdef, mul_zero, neg_zero, exp_zero, one_mul]
      exact max_eq_right (by linarith)
    have hnp : ∫ x in (0:ℝ)..σ, deriv E x ≤ 0 := by
      have h := intervalIntegral.integral_nonneg_of_ae_restrict (μ := volume)
        (f := fun x => -deriv E x) hσ.1 ?_
      · rw [intervalIntegral.integral_neg] at h; linarith
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have hne0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := Measure.ae_ne volume 0
      have hneσ : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ σ := Measure.ae_ne volume σ
      filter_upwards [hEd, hne0, hneσ] with x hx h0x hσx hxI
      have := hx ⟨lt_of_le_of_ne hxI.1 (Ne.symm h0x),
        lt_of_lt_of_le (lt_of_le_of_ne hxI.2 hσx) hσ.2⟩
      simp only [Pi.zero_apply]; linarith
    linarith
  have hDσ : D σ ≤ 0 := by
    have he := exp_pos (-(L * σ))
    have : exp (-(L * σ)) * D σ ≤ exp (-(L * σ)) * 0 := by
      rw [mul_zero]; exact hEσ
    exact le_of_mul_le_mul_left this he
  have := le_antisymm hDσ (hD0 σ)
  simp only [hDdef] at this
  have h1 : -d σ ≤ max (-d σ) 0 := le_max_left _ _
  linarith

namespace Model

/-- **Step 1 of the proof of Theorem 17, along one path.** Two models with the same primitives and
`a̲ = 0`, with the same rate path on `[0, t₁]`, where the consumption function of the second is
below that of the first at every date of `(0, t₁)`. Along a path on which both plans are
feasible, follow their feedback rules above the limit, the second consumes its income at the
limit and satisfies `y_j ≤ c_j(b, t)` for `b > 0` at the dates it spends at the limit, wealth of
the second is at least wealth of the first on `[0, t₁]`. -/
theorem step1_path {N1 N2 : Model} (hP : N1.toPrimitives = N2.toPrimitives)
    (habar : N1.abar = 0) {t1 : ℝ} (ht1 : t1 ∈ Icc 0 N1.T)
    (hr : ∀ s ∈ Icc 0 t1, N1.r s = N2.r s)
    (hP16 : ∀ σ ∈ Ioo 0 t1, ∀ j b, 0 < b → N2.cfun j b σ ≤ N1.cfun j b σ)
    {c1 c2 : ℝ → IState × Path → ℝ} {p : IState × Path}
    (hI1 : IntervalIntegrable (fun s => c1 s p) volume 0 N1.T)
    (hI2 : IntervalIntegrable (fun s => c2 s p) volume 0 N1.T)
    (hw2 : ∀ σ ∈ Icc 0 N1.T, N1.abar ≤ N2.pw c2 σ p)
    (hfb1 : ∀ᵐ σ ∂(volume.restrict (Icc 0 N1.T)), σ ∈ Ioo 0 N1.T → N1.abar < N1.pw c1 σ p →
      c1 σ p = N1.cfunM (state p.1.2 σ p.2) (N1.pw c1 σ p) σ)
    (hfb2 : ∀ᵐ σ ∂(volume.restrict (Icc 0 N1.T)), σ ∈ Ioo 0 N1.T → N1.abar < N2.pw c2 σ p →
      c2 σ p = N2.cfunM (state p.1.2 σ p.2) (N2.pw c2 σ p) σ)
    (hlim2 : ∀ᵐ σ ∂(volume.restrict (Icc 0 N1.T)), σ ∈ Ioo 0 N1.T → N2.pw c2 σ p = N1.abar →
      c2 σ p = N1.y (state p.1.2 σ p.2) + N2.r σ * N1.abar)
    (hfoc2 : ∀ᵐ σ ∂(volume.restrict (Ioo 0 N1.T)), N2.pw c2 σ p = 0 → ∀ b, 0 < b →
      N1.y (state p.1.2 σ p.2) ≤ N2.cfun (state p.1.2 σ p.2) b σ) :
    ∀ σ ∈ Icc 0 t1, N1.pw c1 σ p ≤ N2.pw c2 σ p := by
  have hT : N2.T = N1.T := by rw [show N2.T = N2.toPrimitives.T from rfl, ← hP]
  have hy : N2.y = N1.y := by rw [show N2.y = N2.toPrimitives.y from rfl, ← hP]
  have habar2 : N2.abar = 0 := by rw [show N2.abar = N2.toPrimitives.abar from rfl, ← hP]; exact habar
  have hjsm : Measurable (fun u => state p.1.2 u p.2) := measurable_state_time p.1.2 p.2
  have hsub : uIcc 0 t1 ⊆ uIcc 0 N1.T := by
    rw [uIcc_of_le ht1.1, uIcc_of_le (ht1.1.trans ht1.2)]; exact Icc_subset_Icc le_rfl ht1.2
  have hI1' : IntervalIntegrable (fun s => c1 s p) volume 0 t1 := hI1.mono_set hsub
  have hI2' : IntervalIntegrable (fun s => c2 s p) volume 0 t1 := hI2.mono_set hsub
  obtain ⟨hac1, hder1⟩ := N1.wpath_ac p.1.1 hjsm hI1'
  obtain ⟨hac2, hder2⟩ := N2.wpath_ac p.1.1 hjsm hI2'
  have e1 : (fun σ => N1.pw c1 σ p) = N1.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c1 u p) :=
    funext fun σ => N1.pw_eq_wpath c1 σ p
  have e2 : (fun σ => N2.pw c2 σ p) = N2.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c2 u p) :=
    funext fun σ => N2.pw_eq_wpath c2 σ p
  set d : ℝ → ℝ := fun σ => N2.pw c2 σ p - N1.pw c1 σ p with hddef
  have hdac : AbsolutelyContinuousOnInterval d 0 t1 := by
    have : d = N2.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c2 u p) -
        N1.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c1 u p) := by
      funext σ
      show N2.pw c2 σ p - N1.pw c1 σ p = _
      rw [N1.pw_eq_wpath c1 σ p, N2.pw_eq_wpath c2 σ p]; rfl
    rw [this]; exact hac2.sub hac1
  have hd0 : 0 ≤ d 0 := by
    simp only [hddef, N1.pw_eq_wpath c1 0 p, N2.pw_eq_wpath c2 0 p, N1.wpath_zero,
      N2.wpath_zero, sub_self, le_refl]
  have hstep : ∀ σ ∈ Icc 0 t1, 0 ≤ d σ := by
    refine nonneg_of_deriv_ge (L := N1.rhat) ht1.1 hdac hd0 ?_
    -- the almost everywhere facts, on `volume`
    have hfb1' := (ae_restrict_iff' measurableSet_Icc).mp hfb1
    have hfb2' := (ae_restrict_iff' measurableSet_Icc).mp hfb2
    have hlim2' := (ae_restrict_iff' measurableSet_Icc).mp hlim2
    have hfoc2' := (ae_restrict_iff' measurableSet_Ioo).mp hfoc2
    filter_upwards [hder1, hder2, hfb1', hfb2', hlim2', hfoc2'] with σ hd1 hd2 hf1 hf2 hl2 hfo2
      hσ hneg
    have hσu : σ ∈ uIcc 0 t1 := by rw [uIcc_of_le ht1.1]; exact ⟨hσ.1.le, hσ.2.le⟩
    have hσT : σ ∈ Ioo 0 N1.T := ⟨hσ.1, lt_of_lt_of_le hσ.2 ht1.2⟩
    have hσTc : σ ∈ Icc 0 N1.T := ⟨hσT.1.le, hσT.2.le⟩
    have hD1 := hd1 hσu
    have hD2 := hd2 hσu
    set X1 := N1.pw c1 σ p with hX1
    set X2 := N2.pw c2 σ p with hX2
    have hX1w : N1.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c1 u p) σ = X1 := (N1.pw_eq_wpath c1 σ p).symm
    have hX2w : N2.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c2 u p) σ = X2 := (N2.pw_eq_wpath c2 σ p).symm
    have hlt : X2 < X1 := by simp only [hddef] at hneg; linarith
    have hX2nn : 0 ≤ X2 := by have := hw2 σ hσTc; rw [habar] at this; exact this
    have hX1pos : 0 < X1 := lt_of_le_of_lt hX2nn hlt
    -- the consumption comparison
    set j := state p.1.2 σ p.2 with hj
    have hrσ : N1.r σ = N2.r σ := hr σ ⟨hσ.1.le, hσ.2.le⟩
    have hσI : σ ∈ Ico 0 N1.T := ⟨hσT.1.le, hσT.2⟩
    have hσI2 : σ ∈ Ico 0 N2.T := by rw [hT]; exact hσI
    have hc1eq : c1 σ p = N1.cfun j X1 σ := by
      rw [hf1 hσTc hσT (by rw [habar]; exact hX1pos), N1.cfunM_eq j (by rw [habar]; exact hX1pos) hσI]
    have hcomp : c2 σ p ≤ c1 σ p := by
      rw [hc1eq]
      rcases eq_or_lt_of_le hX2nn with hX20 | hX2pos
      · -- at the limit: income, then `(**)` and Proposition 16
        have hc2y : c2 σ p = N1.y j := by
          rw [hl2 hσTc hσT (by rw [habar]; exact hX20.symm), habar, mul_zero, add_zero]
        rw [hc2y]
        exact (hfo2 hσT hX20.symm X1 hX1pos).trans (hP16 σ hσ j X1 hX1pos)
      · have hc2eq : c2 σ p = N2.cfun j X2 σ := by
          rw [hf2 hσTc hσT (by rw [habar]; exact hX2pos),
            N2.cfunM_eq j (by rw [habar2]; exact hX2pos) hσI2]
        rw [hc2eq]
        refine (hP16 σ hσ j X2 hX2pos).trans ?_
        exact N1.cfun_monotone hσI.1 hσI.2 j (mem_Ioi.mpr (by rw [habar]; exact hX2pos))
          (mem_Ioi.mpr (by rw [habar]; exact hX1pos)) hlt.le
    -- the derivative of `d`
    have hD : HasDerivAt d (N2.wdrift p.1.1 (fun u => state p.1.2 u p.2) (fun u => c2 u p) σ -
        N1.wdrift p.1.1 (fun u => state p.1.2 u p.2) (fun u => c1 u p) σ) σ := by
      have h := hD2.sub hD1
      have : d = fun σ => N2.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c2 u p) σ -
          N1.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c1 u p) σ := by
        funext x; simp only [hddef, N1.pw_eq_wpath c1 x p, N2.pw_eq_wpath c2 x p]
      rw [this]; exact h
    refine ⟨_, hD, ?_⟩
    simp only [wdrift, hX1w, hX2w, hy]
    have hrb : N1.r σ ≤ N1.rhat := (abs_le.mp (N1.abs_r_le σ)).2
    rw [← hrσ]
    have hdσ : d σ = X2 - X1 := rfl
    rw [hdσ]
    nlinarith
  intro σ hσ
  have := hstep σ hσ
  simp only [hddef] at this
  linarith

/-- From almost every date of `[0, T]` and household to almost every household, then almost
every date. -/
lemma ae_path_of_ae_pmeasT (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν]
    {Q : ℝ → IState × Path → Prop} (hQ : MeasurableSet {q : ℝ × (IState × Path) | Q q.1 q.2})
    (h : ∀ᵐ q ∂(M.pmeasT ν), Q q.1 q.2) :
    ∀ᵐ p ∂(M.popP ν), ∀ᵐ σ ∂(volume.restrict (Icc 0 M.T)), Q σ p := by
  unfold pmeasT at h
  have h1 := Measure.ae_ae_of_ae_prod h
  exact (Measure.ae_ae_comm hQ).mp h1

/-- Wealth on `[0, T]` is integrable over households, for a plan feasible on `[0, T]`. -/
lemma integrable_pw_T (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c)
    {t : ℝ} (ht : t ∈ Icc 0 M.T) : Integrable (fun p => M.pw c t p) (M.popP ν) := by
  have hpwm : Measurable fun p => M.pw c t p := by
    have := (M.measurable_pw_joint hc.meas).comp (measurable_const.prodMk measurable_id
      (f := fun _ : IState × Path => t))
    simpa only [Function.comp_def, id] using this
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := ⟨_, rfl⟩
  refine Integrable.of_bound hpwm.aestronglyMeasurable (|M.abar| + |Wm|) ?_
  filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA
  have h1 : M.abar ≤ M.pw c t p := hp.2 t ht
  have h2 : M.pw c t p ≤ Wm := by
    rw [hWm]
    exact (M.lemma19_i_path (A0 := max A0 0) (le_max_right _ _) (le_trans hA.2 (le_max_left _ _))
      (j := p.1.2) (c := sec c p.1) (ω := p.2) (fun s => hc.nonneg s _) hp.1).1 t ht
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [abs_nonneg M.abar, abs_nonneg Wm, le_abs_self Wm, neg_abs_le M.abar]

/-- The state of the household at a date, jointly measurable. -/
lemma measurable_state_q : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
  measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
    measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)

/-- **The feedback rule, path by path.** -/
lemma ae_feedback_path {M : Model} (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hs : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c)
    (hJb : M.Jr ν c ≠ ⊥) (hopt : M.Jr ν c = M.Vr ν) :
    ∀ᵐ p ∂(M.popP ν), ∀ᵐ σ ∂(volume.restrict (Icc 0 M.T)), σ ∈ Ioo 0 M.T →
      M.abar < M.pw c σ p → c σ p = M.cfunM (state p.1.2 σ p.2) (M.pw c σ p) σ := by
  have hA := M.feedback_pop htail hs hc hf hJb hopt
  have hpw := M.measurable_pw_joint hc.meas
  have hQ : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T →
      M.abar < M.pw c q.1 q.2 → c q.1 q.2 = M.cfunM (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1} := by
    have h1 : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T} :=
      measurable_fst measurableSet_Ioo
    have h2 : MeasurableSet {q : ℝ × (IState × Path) | M.abar < M.pw c q.1 q.2} :=
      measurableSet_lt measurable_const hpw
    have hcf : Measurable fun q : ℝ × (IState × Path) =>
        M.cfunM (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1 :=
      measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) =>
        M.cfunM b (M.pw c q.1 q.2) q.1) measurable_state_q
        fun b => (M.measurable_cfunM b).comp (hpw.prodMk measurable_fst)
    have h3 : MeasurableSet {q : ℝ × (IState × Path) | c q.1 q.2 =
        M.cfunM (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1} :=
      measurableSet_eq_fun hc.meas hcf
    have e : {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T → M.abar < M.pw c q.1 q.2 →
        c q.1 q.2 = M.cfunM (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1} =
        {q | q.1 ∈ Ioo 0 M.T}ᶜ ∪ ({q | M.abar < M.pw c q.1 q.2}ᶜ ∪
          {q | c q.1 q.2 = M.cfunM (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1}) := by
      ext q; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
    rw [e]; exact h1.compl.union (h2.compl.union h3)
  refine M.ae_path_of_ae_pmeasT (Q := fun σ p => σ ∈ Ioo 0 M.T →
      M.abar < M.pw c σ p → c σ p = M.cfunM (state p.1.2 σ p.2) (M.pw c σ p) σ) hQ ?_
  filter_upwards [hA] with q hq hq1 hq2
  rw [hq hq1 hq2, M.cfunM_eq _ hq2 ⟨hq1.1.le, hq1.2⟩]

/-- **Consumption at the limit, path by path.** -/
lemma ae_limit_path {M : Model} {ν : Measure IState} [IsProbabilityMeasure ν]
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeas ν c) :
    ∀ᵐ p ∂(M.popP ν), ∀ᵐ σ ∂(volume.restrict (Icc 0 M.T)), σ ∈ Ioo 0 M.T →
      M.pw c σ p = M.abar → c σ p = M.y (state p.1.2 σ p.2) + M.r σ * M.abar := by
  have hB := M.consumption_at_limit_pop hc hf
  have hpw := M.measurable_pw_joint hc.meas
  have hQ : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T →
      M.pw c q.1 q.2 = M.abar → c q.1 q.2 = M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.abar} := by
    have h1 : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T} :=
      measurable_fst measurableSet_Ioo
    have h2 : MeasurableSet {q : ℝ × (IState × Path) | M.pw c q.1 q.2 = M.abar} :=
      measurableSet_eq_fun hpw measurable_const
    have hy : Measurable fun q : ℝ × (IState × Path) =>
        M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.abar :=
      ((measurable_from_top (f := M.y)).comp measurable_state_q).add
        ((M.hr_meas.comp measurable_fst).mul measurable_const)
    have h3 : MeasurableSet {q : ℝ × (IState × Path) | c q.1 q.2 =
        M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.abar} :=
      measurableSet_eq_fun hc.meas hy
    have e : {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T → M.pw c q.1 q.2 = M.abar →
        c q.1 q.2 = M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.abar} =
        {q | q.1 ∈ Ioo 0 M.T}ᶜ ∪ ({q | M.pw c q.1 q.2 = M.abar}ᶜ ∪
          {q | c q.1 q.2 = M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.abar}) := by
      ext q; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
    rw [e]; exact h1.compl.union (h2.compl.union h3)
  exact M.ae_path_of_ae_pmeasT (Q := fun σ p => σ ∈ Ioo 0 M.T →
      M.pw c σ p = M.abar → c σ p = M.y (state p.1.2 σ p.2) + M.r σ * M.abar) hQ hB

/-- **Step 1 of the proof of Theorem 17, for the population.** Two equilibria with the same
primitives and the same initial law, with the same rate path on `[0, t₁]`, where Proposition 16
holds at every date of `(0, t₁)` and the households of the second economy satisfy `limit_foc`:
almost surely, wealth is the same in both economies at every date of `[0, t₁]`. -/
theorem step1_pop {N1 N2 : Model} (hP : N1.toPrimitives = N2.toPrimitives)
    (habar : N1.abar = 0) (htl1 : N1.Tail) (htl2 : N2.Tail) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : N1.Supp ν A0)
    {c1 c2 : ℝ → IState × Path → ℝ}
    (hc1 : IsPPlan c1) (hf1 : N1.PFeas ν c1) (hb1 : N1.Jr ν c1 ≠ ⊥) (ho1 : N1.Jr ν c1 = N1.Vr ν)
    (hc2 : IsPPlan c2) (hf2 : N2.PFeas ν c2) (hb2 : N2.Jr ν c2 ≠ ⊥) (ho2 : N2.Jr ν c2 = N2.Vr ν)
    {B : ℝ} (hcl1 : ∀ σ ∈ Icc 0 N1.T, N1.aggW ν c1 σ = B)
    (hcl2 : ∀ σ ∈ Icc 0 N1.T, N2.aggW ν c2 σ = B)
    {t1 : ℝ} (ht1 : t1 ∈ Icc 0 N1.T) (hr : ∀ s ∈ Icc 0 t1, N1.r s = N2.r s)
    (hP16 : ∀ σ ∈ Ioo 0 t1, ∀ j b, 0 < b → N2.cfun j b σ ≤ N1.cfun j b σ)
    (hfoc2 : ∀ᵐ p ∂(N1.popP ν), ∀ᵐ σ ∂(volume.restrict (Ioo 0 N1.T)), N2.pw c2 σ p = 0 →
      ∀ b, 0 < b → N1.y (state p.1.2 σ p.2) ≤ N2.cfun (state p.1.2 σ p.2) b σ) :
    ∀ᵐ p ∂(N1.popP ν), ∀ σ ∈ Icc 0 t1, N1.pw c1 σ p = N2.pw c2 σ p := by
  have hT : N2.T = N1.T := by rw [show N2.T = N2.toPrimitives.T from rfl, ← hP]
  have hy : N2.y = N1.y := by rw [show N2.y = N2.toPrimitives.y from rfl, ← hP]
  have habar2 : N2.abar = N1.abar := by rw [show N2.abar = N2.toPrimitives.abar from rfl, ← hP]
  have hpop : N2.popP ν = N1.popP ν := st_popP_congr hP.symm ν
  have hsupp2 : N2.Supp ν A0 := st_Supp_congr hP hsupp
  -- the path by path comparison
  have hfb1 := ae_feedback_path htl1 hsupp hc1 hf1 hb1 ho1
  have hfb2 := ae_feedback_path htl2 hsupp2 hc2 hf2 hb2 ho2
  have hlim2 := ae_limit_path (M := N2) hc2 hf2
  rw [hpop] at hfb2 hlim2
  have hf2' : ∀ᵐ p ∂(N1.popP ν), IntervalIntegrable (fun s => c2 s p) volume 0 N2.T ∧
      ∀ σ ∈ Icc 0 N2.T, N2.abar ≤ N2.pw c2 σ p := by
    have := hf2; unfold PFeas at this; rw [hpop] at this; exact this
  have hle : ∀ᵐ p ∂(N1.popP ν), ∀ σ ∈ Icc 0 t1, N1.pw c1 σ p ≤ N2.pw c2 σ p := by
    filter_upwards [hf1, hf2', hfb1, hfb2, hlim2, hfoc2] with p hp1 hp2 hq1 hq2 hl2 hfo
    rw [hT] at hp2 hq2 hl2
    refine step1_path hP habar ht1 hr hP16 hp1.1 hp2.1 (fun σ hσ => ?_) hq1 ?_ ?_ hfo
    · rw [← habar2]; exact hp2.2 σ hσ
    · filter_upwards [hq2] with σ h h1 h2
      exact h h1 (by rw [habar2]; exact h2)
    · filter_upwards [hl2] with σ h h1 h2
      rw [h h1 (by rw [habar2]; exact h2), hy, habar2]
  -- clearing: equality at each date
  have heq_at : ∀ σ ∈ Icc 0 t1, ∀ᵐ p ∂(N1.popP ν), N1.pw c1 σ p = N2.pw c2 σ p := by
    intro σ hσ
    have hσT : σ ∈ Icc 0 N1.T := ⟨hσ.1, hσ.2.trans ht1.2⟩
    have hi1 := N1.integrable_pw_T hsupp hc1 hf1 hσT
    have hi2 : Integrable (fun p => N2.pw c2 σ p) (N1.popP ν) := by
      rw [← hpop]; exact N2.integrable_pw_T hsupp2 hc2 hf2 (by rw [hT]; exact hσT)
    have hnn : 0 ≤ᵐ[N1.popP ν] fun p => N2.pw c2 σ p - N1.pw c1 σ p := by
      filter_upwards [hle] with p hp
      exact sub_nonneg.mpr (hp σ hσ)
    have hint0 : ∫ p, (N2.pw c2 σ p - N1.pw c1 σ p) ∂(N1.popP ν) = 0 := by
      rw [integral_sub hi2 hi1]
      have e1 : ∫ p, N1.pw c1 σ p ∂(N1.popP ν) = B := hcl1 σ hσT
      have e2 : ∫ p, N2.pw c2 σ p ∂(N1.popP ν) = B := by
        rw [← hpop]; exact hcl2 σ hσT
      rw [e1, e2, sub_self]
    have := (integral_eq_zero_iff_of_nonneg_ae hnn (hi2.sub hi1)).mp hint0
    filter_upwards [this] with p hp
    have : N2.pw c2 σ p - N1.pw c1 σ p = 0 := hp
    linarith
  -- at all dates at once: rational dates, `t₁`, and continuity
  have hrat : ∀ᵐ p ∂(N1.popP ν), ∀ q : ℚ, (q:ℝ) ∈ Icc 0 t1 →
      N1.pw c1 q p = N2.pw c2 q p := by
    rw [ae_all_iff]; intro q
    by_cases hq : (q:ℝ) ∈ Icc 0 t1
    · filter_upwards [heq_at q hq] with p hp _ using hp
    · exact ae_of_all _ fun p h => absurd h hq
  filter_upwards [hrat, hf1, hf2', heq_at t1 ⟨ht1.1, le_rfl⟩] with p hp hp1 hp2 hpt1
  intro σ hσ
  rcases eq_or_lt_of_le hσ.2 with hσt | hσt
  · rw [hσt]; exact hpt1
  -- continuity of both wealth paths on `[0, t₁]`
  have hc1c : ContinuousOn (fun s => N1.pw c1 s p) (Icc 0 t1) := by
    have hI : IntervalIntegrable (fun s => c1 s p) volume 0 t1 := hp1.1.mono_set (by
      rw [uIcc_of_le ht1.1, uIcc_of_le (ht1.1.trans ht1.2)]; exact Icc_subset_Icc le_rfl ht1.2)
    have := (N1.wpath_ac p.1.1 (measurable_state_time p.1.2 p.2) hI).1.continuousOn
    rw [uIcc_of_le ht1.1] at this
    exact this.congr fun s _ => N1.pw_eq_wpath c1 s p
  have hc2c : ContinuousOn (fun s => N2.pw c2 s p) (Icc 0 t1) := by
    have hI : IntervalIntegrable (fun s => c2 s p) volume 0 t1 := hp2.1.mono_set (by
      rw [uIcc_of_le ht1.1, uIcc_of_le (by rw [hT]; exact ht1.1.trans ht1.2)]
      exact Icc_subset_Icc le_rfl (by rw [hT]; exact ht1.2))
    have := (N2.wpath_ac p.1.1 (measurable_state_time p.1.2 p.2) hI).1.continuousOn
    rw [uIcc_of_le ht1.1] at this
    exact this.congr fun s _ => N2.pw_eq_wpath c2 s p
  -- approach `σ < t₁` by rationals from the right
  have hdiff : ContinuousOn (fun s => N1.pw c1 s p - N2.pw c2 s p) (Icc 0 t1) := hc1c.sub hc2c
  have hseq : ∃ q : ℕ → ℚ, (∀ n, (q n : ℝ) ∈ Icc 0 t1) ∧ Tendsto (fun n => (q n : ℝ)) atTop (𝓝 σ) := by
    have hfreq : ∀ n : ℕ, ∃ q : ℚ, σ < q ∧ (q : ℝ) < min t1 (σ + 1 / (n + 1)) := fun n => by
      have h0 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      exact exists_rat_btwn (lt_min hσt (by linarith))
    choose q hq1 hq2 using hfreq
    refine ⟨q, fun n => ⟨by linarith [hσ.1, hq1 n], (hq2 n).le.trans (min_le_left _ _)⟩, ?_⟩
    have h1 : Tendsto (fun n : ℕ => σ + 1 / ((n:ℝ) + 1)) atTop (𝓝 σ) := by
      have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have := h2.const_add σ
      rwa [add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => (hq1 n).le)
      (fun n => (hq2 n).le.trans (min_le_right _ _))
  obtain ⟨q, hqI, hqlim⟩ := hseq
  have hlim : Tendsto (fun n => N1.pw c1 (q n) p - N2.pw c2 (q n) p) atTop
      (𝓝 (N1.pw c1 σ p - N2.pw c2 σ p)) :=
    (hdiff σ hσ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hqlim, Eventually.of_forall hqI⟩)
  have hzero : ∀ n, N1.pw c1 (q n) p - N2.pw c2 (q n) p = 0 := fun n => by
    rw [hp (q n) (hqI n), sub_self]
  simp only [hzero] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith

end Model

end MFG.Household
