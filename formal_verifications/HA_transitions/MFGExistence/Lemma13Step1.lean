import MFGExistence.Aggregate
import MFGExistence.Stability

/-!
# Lemma 13, Step 1: optimal consumption is bounded below

Step 1 of the proof of Lemma 13 shows that optimal consumption is at least
`c̲ = z̲ K^{-1/γ}`, where `K = e^{(r̂ - ρ)^+ T}` bounds `e^{-ρ(s-t) + R(t,s)}` for `0 ≤ t ≤ s`
and `z̲` is the lower bound of disposable income at the limit (`z̲ = y₁` when `a̲ = 0`, the case
of Lemma 13; the argument does not use `a̲ = 0`).

Fix `κ < c̲`, a date `t₀ ≥ 0`, `h > 0` and `ε ∈ (0, 1]`, and let `E` be the set of dates in
`(t₀, t₀ + h]` and households that consume less than `κ`. The deviation consumes `c + ε` on `E`
and is reflected at the limit (`stRefl`, the reflected plan of Lemma 21): where the reflected
path sits at the limit, it consumes disposable income, which is at least `z̲`. By concavity, its
payoff exceeds that of `c` by at least
`ε e^{-ρ t₀} ((κ + ε)^{-γ} e^{-ρh} - z̲^{-γ} K e^{r̂ h}) |E|`,
because the regulator is at most the extra consumption at prices of date zero and increases only
after `t₀`. Since `κ^{-γ} > z̲^{-γ} K`, the bracket is positive for small `ε` and `h`, so
optimality forces `|E| = 0` (`l13_null`). Covering `[0, ∞)` by such intervals gives the bound
(`l13_step1`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable (M : Model)

/-- `K = e^{(r̂ - ρ)^+ T}`, the bound on `e^{-ρ(s-t) + R(t,s)}` for `0 ≤ t ≤ s`. -/
noncomputable def l13_K13 : ℝ := exp (max (M.rhi - M.ρ) 0 * M.T)

/-- The lower bound `c̲ = z̲ K^{-1/γ}` of Step 1 of the proof of Lemma 13. -/
noncomputable def l13_clow : ℝ := M.zlo * M.l13_K13 ^ (-M.γ⁻¹)

variable {M}

lemma l13_K13_pos : 0 < M.l13_K13 := exp_pos _

lemma l13_one_le_K13 : 1 ≤ M.l13_K13 :=
  one_le_exp (mul_nonneg (le_max_right _ _) M.hT.le)

lemma l13_clow_pos : 0 < M.l13_clow := mul_pos M.zlo_pos (rpow_pos_of_pos l13_K13_pos _)

lemma l13_clow_rpow : M.l13_clow ^ (-M.γ) = M.zlo ^ (-M.γ) * M.l13_K13 := by
  unfold l13_clow
  rw [mul_rpow M.zlo_pos.le (rpow_nonneg l13_K13_pos.le _), ← rpow_mul l13_K13_pos.le,
    neg_mul_neg, inv_mul_cancel₀ M.hγ.ne', rpow_one]

/-- `e^{-ρ s + R(s)} ≤ K e^{-ρ t + R(t)}` for `0 ≤ t ≤ s`. -/
lemma l13_exp_rho_R_le (htail : M.Tail) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    exp (-(M.ρ * s) + M.R s) ≤ M.l13_K13 * exp (-(M.ρ * t) + M.R t) := by
  unfold l13_K13
  rw [← exp_add]
  refine exp_le_exp.mpr ?_
  have hm0 : 0 ≤ max (M.rhi - M.ρ) 0 := le_max_right _ _
  have hm1 : M.rhi - M.ρ ≤ max (M.rhi - M.ρ) 0 := le_max_left _ _
  have hρ := M.hρ
  have hrinf := M.hrinfρ
  rcases le_total s M.T with hsT | hsT
  · have h1 := M.R_sub_le_rhi hts
    have h2 : (M.rhi - M.ρ) * (s - t) ≤ max (M.rhi - M.ρ) 0 * (s - t) :=
      mul_le_mul_of_nonneg_right hm1 (by linarith)
    have h3 : max (M.rhi - M.ρ) 0 * (s - t) ≤ max (M.rhi - M.ρ) 0 * M.T :=
      mul_le_mul_of_nonneg_left (by linarith) hm0
    nlinarith
  · rcases le_total t M.T with htT | htT
    · have h1 := M.R_sub_le_rhi htT
      have h2 := M.R_tail htail hsT
      have h3 : (M.rhi - M.ρ) * (M.T - t) ≤ max (M.rhi - M.ρ) 0 * (M.T - t) :=
        mul_le_mul_of_nonneg_right hm1 (by linarith)
      have h4 : max (M.rhi - M.ρ) 0 * (M.T - t) ≤ max (M.rhi - M.ρ) 0 * M.T :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
      have h5 : (M.rinf - M.ρ) * (s - M.T) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith
    · have h1 := M.R_tail htail hsT
      have h2 := M.R_tail htail htT
      have h5 : (M.rinf - M.ρ) * (s - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have h6 : 0 ≤ max (M.rhi - M.ρ) 0 * M.T := mul_nonneg hm0 M.hT.le
      nlinarith

/-- `e^{-R(s)} ≤ e^{-R(t₀) + r̂ h}` for `s ∈ [t₀, t₀ + h]`. -/
lemma l13_exp_neg_R_le_of_near {t0 h s : ℝ} (hs : s ∈ Icc t0 (t0 + h)) :
    exp (-M.R s) ≤ exp (-M.R t0 + M.rhat * h) := by
  refine exp_le_exp.mpr ?_
  have := M.R_lip s t0
  rw [abs_le] at this
  have h1 : |s - t0| ≤ h := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
  have h2 : M.rhat * |s - t0| ≤ M.rhat * h := mul_le_mul_of_nonneg_left h1 M.rhat_nonneg
  linarith [this.1]

/-! ## The deviation -/

/-- Dates in `(t₀, t₀ + h]` and households that consume less than `κ`. -/
def l13E (c : ℝ → IState × Path → ℝ) (κ t0 h : ℝ) : Set (ℝ × (IState × Path)) :=
  {q | q.1 ∈ Ioc t0 (t0 + h) ∧ c q.1 q.2 < κ}

/-- The indicator of a set of dates and households. -/
noncomputable def l13ind (E : Set (ℝ × (IState × Path))) (s : ℝ) (p : IState × Path) : ℝ :=
  E.indicator (fun _ => (1:ℝ)) (s, p)

/-- Consume `ε` more on `E`. -/
noncomputable def l13Up (c : ℝ → IState × Path → ℝ) (E : Set (ℝ × (IState × Path))) (ε s : ℝ)
    (p : IState × Path) : ℝ :=
  c s p + ε * l13ind E s p

section Dev

variable {c : ℝ → IState × Path → ℝ} {κ t0 h ε : ℝ}

lemma l13ind_nonneg (E : Set (ℝ × (IState × Path))) (s : ℝ) (p : IState × Path) :
    0 ≤ l13ind E s p := by
  unfold l13ind; exact indicator_nonneg (fun _ _ => zero_le_one) _

lemma l13ind_le_one (E : Set (ℝ × (IState × Path))) (s : ℝ) (p : IState × Path) :
    l13ind E s p ≤ 1 := by
  unfold l13ind
  by_cases hq : (s, p) ∈ E
  · rw [indicator_of_mem hq]
  · rw [indicator_of_notMem hq]; exact zero_le_one

lemma l13_measurableSet_l13E (hc : IsPPlan c) : MeasurableSet (l13E c κ t0 h) := by
  have h1 : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Ioc t0 (t0 + h)} :=
    measurableSet_Ioc.preimage measurable_fst
  have h2 : MeasurableSet {q : ℝ × (IState × Path) | c q.1 q.2 < κ} :=
    measurableSet_lt hc.meas measurable_const
  exact h1.inter h2

lemma l13_measurable_l13ind {E : Set (ℝ × (IState × Path))} (hE : MeasurableSet E) :
    Measurable (Function.uncurry (l13ind E)) := by
  have e : Function.uncurry (l13ind E) = E.indicator fun _ => (1:ℝ) := by funext q; rfl
  rw [e]; exact measurable_const.indicator hE

lemma l13ind_E_eq_zero {s : ℝ} (hs : s ∉ Ioc t0 (t0 + h)) (p : IState × Path) :
    l13ind (l13E c κ t0 h) s p = 0 := by
  unfold l13ind
  rw [indicator_of_notMem]
  exact fun hq => hs hq.1

lemma l13ind_E_adapted (hc : IsPPlan c) {σ : ℝ} (hσ : 0 ≤ σ) (x : IState) {ω ω' : Path}
    (hn : Nice ω) (hn' : Nice ω') (hs : SameHist σ ω ω') :
    l13ind (l13E c κ t0 h) σ (x, ω) = l13ind (l13E c κ t0 h) σ (x, ω') := by
  have hiff : (σ, (x, ω)) ∈ l13E c κ t0 h ↔ (σ, (x, ω')) ∈ l13E c κ t0 h := by
    simp only [l13E, mem_ofPred_eq]
    rw [hc.adapted σ hσ x ω ω' hn hn' hs]
  unfold l13ind
  by_cases hq : (σ, (x, ω)) ∈ l13E c κ t0 h
  · rw [indicator_of_mem hq, indicator_of_mem (hiff.mp hq)]
  · rw [indicator_of_notMem hq, indicator_of_notMem (fun h' => hq (hiff.mpr h'))]

/-- The deviation that consumes `ε` more on `E` is a plan. -/
lemma l13_isPPlan_l13Up (hc : IsPPlan c) (hε : 0 ≤ ε) :
    IsPPlan (l13Up c (l13E c κ t0 h) ε) where
  meas := by
    have e : Function.uncurry (l13Up c (l13E c κ t0 h) ε) = fun q =>
        c q.1 q.2 + ε * Function.uncurry (l13ind (l13E c κ t0 h)) q := by funext q; rfl
    rw [e]
    exact hc.meas.add ((l13_measurable_l13ind (l13_measurableSet_l13E hc)).const_mul ε)
  nonneg := fun s p => add_nonneg (hc.nonneg s p) (mul_nonneg hε (l13ind_nonneg _ s p))
  adapted := fun σ hσ x ω ω' hn hn' hs => by
    unfold l13Up
    rw [hc.adapted σ hσ x ω ω' hn hn' hs, l13ind_E_adapted hc hσ x hn hn' hs]

lemma l13_intervalIntegrable_l13ind (hc : IsPPlan c) (p : IState × Path) (u w : ℝ) :
    IntervalIntegrable (fun s => l13ind (l13E c κ t0 h) s p) volume u w := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    ((l13_measurable_l13ind (l13_measurableSet_l13E hc)).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  show ‖l13ind (l13E c κ t0 h) s p‖ ≤ ‖(1:ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (l13ind_nonneg _ s p), abs_one]
  exact l13ind_le_one _ s p

/-- At prices of date zero, the extra consumption up to `σ` is at most the total
`∫_{(t₀, t₀+h]} e^{-R} 1_E`. -/
lemma l13_integral_l13ind_le (hc : IsPPlan c) (ht0 : 0 ≤ t0) {σ : ℝ} (hσ : 0 ≤ σ)
    (p : IState × Path) :
    ∫ s in (0:ℝ)..σ, exp (-M.R s) * l13ind (l13E c κ t0 h) s p ≤
      ∫ s in Ioc t0 (t0 + h), exp (-M.R s) * l13ind (l13E c κ t0 h) s p := by
  have hm : Measurable fun s => exp (-M.R s) * l13ind (l13E c κ t0 h) s p :=
    (M.continuous_R.neg.rexp.measurable).mul ((l13_measurable_l13ind (l13_measurableSet_l13E hc)).comp
      (measurable_id.prodMk measurable_const))
  have hint : IntegrableOn (fun s => exp (-M.R s) * l13ind (l13E c κ t0 h) s p)
      (Ioc 0 (max σ (t0 + h))) := by
    refine Integrable.mono' (integrable_const (exp (M.rhat * max σ (t0 + h))))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (l13ind_nonneg _ s p))]
    have h1 : exp (-M.R s) ≤ exp (M.rhat * max σ (t0 + h)) := by
      refine exp_le_exp.mpr ?_
      have := M.neg_R_le s hs.1.le
      have : M.rhat * s ≤ M.rhat * max σ (t0 + h) :=
        mul_le_mul_of_nonneg_left hs.2 M.rhat_nonneg
      linarith
    calc exp (-M.R s) * l13ind (l13E c κ t0 h) s p ≤ exp (-M.R s) * 1 :=
          mul_le_mul_of_nonneg_left (l13ind_le_one _ s p) (exp_pos _).le
      _ ≤ exp (M.rhat * max σ (t0 + h)) := by rw [mul_one]; exact h1
  rw [intervalIntegral.integral_of_le hσ]
  have hsplit : ∫ s in Ioc 0 σ, exp (-M.R s) * l13ind (l13E c κ t0 h) s p =
      ∫ s in Ioc 0 σ ∩ Ioc t0 (t0 + h), exp (-M.R s) * l13ind (l13E c κ t0 h) s p := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioc (a := (0:ℝ)) (b := σ)) inter_subset_left
    intro s hs
    rw [l13ind_E_eq_zero (fun h' => hs.2 ⟨hs.1, h'⟩), mul_zero]
  rw [hsplit]
  refine setIntegral_mono_set ?_ ?_ ?_
  · exact hint.mono_set (Ioc_subset_Ioc ht0 (le_max_right _ _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    exact mul_nonneg (exp_pos _).le (l13ind_nonneg _ s p)
  · exact (ae_of_all _ inter_subset_right)

end Dev

/-! ## The payoff comparison -/

section Null

variable {c : ℝ → IState × Path → ℝ} {κ t0 h ε : ℝ}

/-- Pointwise: on `E` the deviation gains at least `ε (κ + ε)^{-γ}` of utility. -/
lemma l13_util_gain (hc : IsPPlan c) (hε : 0 < ε) (q : ℝ × (IState × Path))
    (hq : 1 ≤ M.γ → 0 < c q.1 q.2) :
    M.prun c q + exp (-(M.ρ * q.1)) * (ε * (κ + ε) ^ (-M.γ)) * l13ind (l13E c κ t0 h) q.1 q.2 ≤
      M.prun (l13Up c (l13E c κ t0 h) ε) q := by
  obtain ⟨s, p⟩ := q
  simp only at hq ⊢
  have hc0 := hc.nonneg s p
  have hgain : util M.γ (c s p) + ε * (κ + ε) ^ (-M.γ) * l13ind (l13E c κ t0 h) s p ≤
      util M.γ (l13Up c (l13E c κ t0 h) ε s p) := by
    by_cases hqE : (s, p) ∈ l13E c κ t0 h
    · have hind : l13ind (l13E c κ t0 h) s p = 1 := by unfold l13ind; rw [indicator_of_mem hqE]
      have hc' : l13Up c (l13E c κ t0 h) ε s p = c s p + ε * 1 := by unfold l13Up; rw [hind]
      rw [hind, hc']
      have := util_add_ge M.hγ hc0 zero_le_one hε hq
      have hlt : c s p + ε * 1 ≤ κ + ε := by have := hqE.2; linarith
      have hpos : 0 < c s p + ε * 1 := by linarith
      have hr : (κ + ε) ^ (-M.γ) ≤ (c s p + ε * 1) ^ (-M.γ) :=
        rpow_le_rpow_of_nonpos hpos hlt (by linarith [M.hγ])
      nlinarith
    · have hind : l13ind (l13E c κ t0 h) s p = 0 := by
        unfold l13ind; rw [indicator_of_notMem hqE]
      have hc' : l13Up c (l13E c κ t0 h) ε s p = c s p := by
        unfold l13Up; rw [hind, mul_zero, add_zero]
      rw [hind, hc', mul_zero, add_zero]
  have he := exp_pos (-(M.ρ * s))
  unfold prun
  simp only
  have := mul_le_mul_of_nonneg_left hgain he.le
  nlinarith

/-- Pointwise: cutting consumption to disposable income at the limit loses at most `z̲^{-γ}` per
unit of consumption cut, and never gains. -/
lemma l13_util_cut (hc : IsPPlan c) (hε : 0 < ε) (q : ℝ × (IState × Path))
    (hq : 1 ≤ M.γ → 0 < c q.1 q.2) :
    M.prun (l13Up c (l13E c κ t0 h) ε) q - M.zlo ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
        (l13Up c (l13E c κ t0 h) ε q.1 q.2 - M.stRefl M.r (l13Up c (l13E c κ t0 h) ε) q.1 q.2)) ≤
      M.prun (M.stRefl M.r (l13Up c (l13E c κ t0 h) ε)) q ∧
    M.prun (M.stRefl M.r (l13Up c (l13E c κ t0 h) ε)) q ≤
      M.prun (l13Up c (l13E c κ t0 h) ε) q := by
  obtain ⟨s, p⟩ := q
  simp only at hq ⊢
  set c' := l13Up c (l13E c κ t0 h) ε with hc'def
  have hc0 := hc.nonneg s p
  have hc'0 : 0 ≤ c' s p := add_nonneg hc0 (mul_nonneg hε.le (l13ind_nonneg _ s p))
  have hc'pos : 1 ≤ M.γ → 0 < c' s p := fun hγ =>
    add_pos_of_pos_of_nonneg (hq hγ) (mul_nonneg hε.le (l13ind_nonneg _ s p))
  have hd := M.dispInc_ge (state p.1.2 s p.2) (M.hr_hi s)
  obtain ⟨h1, h2⟩ := util_cut M.hγ hc'0 hc'pos M.zlo_pos hd
    (0 ≤ s ∧ ellR M.y M.r M.abar p.1.2 p.1.1 (sec c' p.1) s p.2 =
      GR M.y M.r M.abar p.1.2 p.1.1 (sec c' p.1) s p.2)
  have hrefl : M.stRefl M.r c' s p = c' s p - (if (0 ≤ s ∧ ellR M.y M.r M.abar p.1.2 p.1.1
      (sec c' p.1) s p.2 = GR M.y M.r M.abar p.1.2 p.1.1 (sec c' p.1) s p.2) then
      max (c' s p - (M.y (state p.1.2 s p.2) + M.r s * M.abar)) 0 else 0) := rfl
  rw [← hrefl] at h1 h2
  have he := exp_pos (-(M.ρ * s))
  unfold prun
  simp only
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 he.le]
  · exact mul_le_mul_of_nonneg_left h2 he.le

/-- Wealth of the deviation from `a₀ + Δ`, in terms of the wealth of `c`. -/
lemma l13_wealth_l13Up {p : IState × Path} {σ : ℝ} (hc : IsPPlan c)
    (hcI : IntervalIntegrable (fun s => c s p) volume 0 σ) (Δ : ℝ) :
    wealth M.y (Dg M.r) (p.1.1 + Δ) p.1.2 (sec (l13Up c (l13E c κ t0 h) ε) p.1) σ p.2 =
      M.pw c σ p + exp (M.R σ) *
        (Δ - ε * ∫ s in (0:ℝ)..σ, exp (-M.R s) * l13ind (l13E c κ t0 h) s p) := by
  rw [M.pw_eq]
  unfold wealth sec l13Up
  simp only [Prod.mk.eta]
  have hDg : Dg M.r = M.R := rfl
  rw [hDg]
  have h1 : IntervalIntegrable (fun s => exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p))
      volume 0 σ := by
    have := (M.intervalIntegrable_ey p.1.2 p.2 0 σ).sub
      (hcI.continuousOn_mul M.continuous_R.neg.rexp.continuousOn)
    exact this.congr (fun s _ => by simp only [Pi.neg_apply]; ring)
  have h2 : IntervalIntegrable (fun s => exp (-M.R s) * l13ind (l13E c κ t0 h) s p) volume 0 σ :=
    (l13_intervalIntegrable_l13ind hc p 0 σ).continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have e : ∫ τ in (0:ℝ)..σ, exp (-M.R τ) *
      (M.y (state p.1.2 τ p.2) - (c τ p + ε * l13ind (l13E c κ t0 h) τ p)) =
      (∫ τ in (0:ℝ)..σ, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)) -
        ε * ∫ τ in (0:ℝ)..σ, exp (-M.R τ) * l13ind (l13E c κ t0 h) τ p := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h1 (h2.const_mul ε)]
    congr 1; funext τ; ring
  rw [e]; ring

/-- Before `t₀` the deviation does not change consumption. -/
lemma l13_integral_l13ind_eq_zero {σ : ℝ} (hσ : σ ∈ Icc 0 t0) (p : IState × Path) :
    ∫ s in (0:ℝ)..σ, exp (-M.R s) * l13ind (l13E c κ t0 h) s p = 0 := by
  rw [intervalIntegral.integral_of_le hσ.1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  rw [l13ind_E_eq_zero (fun h' => absurd (lt_of_lt_of_le h'.1 (le_trans hs.2 hσ.2)) (lt_irrefl _)),
    mul_zero]

set_option maxHeartbeats 4000000 in
-- the payoff comparison for the reflected plan elaborates slowly
/-- **Step 1 of the proof of Lemma 13, one interval.** If
`z̲^{-γ} K e^{r̂ h} < (κ + ε)^{-γ} e^{-ρ h}`, almost no household consumes less than `κ` at
dates in `(t₀, t₀ + h]`. -/
theorem l13_null (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) (hκ : 0 < κ) (ht0 : 0 ≤ t0) (hε : 0 < ε)
    (hB : M.zlo ^ (-M.γ) * M.l13_K13 * exp (M.rhat * h) < (κ + ε) ^ (-M.γ) * exp (-(M.ρ * h))) :
    M.pmeasI ν (l13E c κ t0 h) = 0 := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = l13E c κ t0 h := ⟨_, rfl⟩
  obtain ⟨c', hc'def⟩ : ∃ c', c' = l13Up c E ε := ⟨_, rfl⟩
  obtain ⟨ct, hctdef⟩ : ∃ ct, ct = M.stRefl M.r c' := ⟨_, rfl⟩
  rw [← hEdef]
  have hEm : MeasurableSet E := by rw [hEdef]; exact l13_measurableSet_l13E hc
  have hc'P : IsPPlan c' := by rw [hc'def, hEdef]; exact l13_isPPlan_l13Up hc hε.le
  have hm : Measurable M.r := M.hr_meas
  have hb : ∀ s, |M.r s| ≤ M.rhat := M.abs_r_le
  have hpos : ∀ s i, 0 ≤ M.y i + M.r s * M.abar := fun s i => (M.dispInc_pos i (M.hr_hi s)).le
  have hctP : IsPPlan ct := by rw [hctdef]; exact st_isPPlan_refl hm hb hpos hc'P
  have hsec : ∀ x : IState, sec ct x = reflPlan M.y M.r M.abar x.2 x.1 (sec c' x) := by
    intro x; rw [hctdef]; rfl
  have hle : ∀ σ p, ct σ p ≤ c' σ p := fun σ p => by rw [hctdef]; exact st_refl_le c' σ p
  have hge : ∀ σ p, min (c' σ p) M.zlo ≤ ct σ p := fun σ p => by
    rw [hctdef]; exact st_refl_ge M.hr_hi c' σ p
  have hc'eq : ∀ s p, c' s p = c s p + ε * l13ind E s p := fun s p => by rw [hc'def]; rfl
  have hindm : Measurable (Function.uncurry (l13ind E)) := l13_measurable_l13ind hEm
  -- along a good path
  have hpath : ∀ᵐ p ∂(M.popP ν), (∀ σ, 0 ≤ σ →
      IntervalIntegrable (fun s => ct s p) volume 0 σ ∧ M.abar ≤ M.pw ct σ p) ∧
      IntegrableOn (fun s => exp (-(M.ρ * s)) * (c' s p - ct s p)) (Ici 0) ∧
      ∫ s in Ici 0, exp (-(M.ρ * s)) * (c' s p - ct s p) ≤
        M.l13_K13 * exp (-(M.ρ * t0)) * exp (M.rhat * h) * ε * ∫ s in Ici 0, l13ind E s p := by
    filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA
    have hindI : ∀ u w, IntervalIntegrable (fun s => l13ind E s p) volume u w := by
      intro u w; rw [hEdef]; exact l13_intervalIntegrable_l13ind hc p u w
    have hcI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => sec c' p.1 τ p.2) volume 0 σ := by
      intro σ hσ
      have := (hp σ hσ).1.add ((hindI 0 σ).const_mul ε)
      refine this.congr (fun τ _ => ?_)
      simp only [sec, Prod.mk.eta, hc'eq]
    -- the extra consumption at prices of date zero
    obtain ⟨Δ, hΔdef⟩ : ∃ Δ, Δ = ε * ∫ s in Ioc t0 (t0 + h), exp (-M.R s) * l13ind E s p :=
      ⟨_, rfl⟩
    have hΔ0 : 0 ≤ Δ := by
      rw [hΔdef]
      exact mul_nonneg hε.le (setIntegral_nonneg measurableSet_Ioc fun s _ =>
        mul_nonneg (exp_pos _).le (l13ind_nonneg _ s p))
    have hfe : ∀ σ, 0 ≤ σ → M.abar ≤
        wealth M.y (Dg M.r) (p.1.1 + Δ) p.1.2 (sec c' p.1) σ p.2 := by
      intro σ hσ
      have hw := l13_wealth_l13Up (M := M) (κ := κ) (t0 := t0) (h := h) (ε := ε) (Δ := Δ) hc (hp σ hσ).1
      rw [← hEdef, ← hc'def] at hw
      rw [hw]
      have hI := l13_integral_l13ind_le (M := M) (κ := κ) (h := h) hc ht0 hσ p
      rw [← hEdef] at hI
      have h1 : ε * ∫ s in (0:ℝ)..σ, exp (-M.R s) * l13ind E s p ≤ Δ := by
        rw [hΔdef]; exact mul_le_mul_of_nonneg_left hI hε.le
      have h2 := (hp σ hσ).2
      have h3 := exp_pos (M.R σ)
      nlinarith
    have hfe0 : ∀ σ ∈ Icc 0 t0, M.abar ≤
        wealth M.y (Dg M.r) (p.1.1 + 0) p.1.2 (sec c' p.1) σ p.2 := by
      intro σ hσ
      have hw := l13_wealth_l13Up (M := M) (κ := κ) (t0 := t0) (h := h) (ε := ε) (Δ := 0) hc (hp σ hσ.1).1
      rw [← hEdef, ← hc'def] at hw
      rw [hw]
      have hz := l13_integral_l13ind_eq_zero (M := M) (c := c) (κ := κ) (h := h) hσ p
      rw [← hEdef] at hz
      rw [hz, mul_zero, sub_zero, mul_zero, add_zero]
      exact (hp σ hσ.1).2
    -- the cut in consumption at prices of date zero
    have hcut : ∀ S, 0 ≤ S → ∫ τ in (0:ℝ)..S, exp (-M.R τ) * (c' τ p - ct τ p) =
        ellR M.y M.r M.abar p.1.2 p.1.1 (sec c' p.1) S p.2 := by
      intro S hS
      have := integral_cut_eq (y := M.y) (abar := M.abar) (j := p.1.2) (a := p.1.1) hm hb hS
        hA.1 (hcI S hS) ⟨hS, le_rfl⟩
      rw [← hsec p.1] at this
      exact this
    have hcutle : ∀ S, 0 ≤ S → ∫ τ in (0:ℝ)..S, exp (-M.R τ) * (c' τ p - ct τ p) ≤ Δ := by
      intro S hS
      rw [hcut S hS]
      exact ellR_le hm hb hΔ0 (hcI S hS) (fun σ hσ => hfe σ hσ.1) ⟨hS, le_rfl⟩
    have hnn : ∀ s, 0 ≤ c' s p - ct s p := fun s => by linarith [hle s p]
    have hc'm : Measurable fun s => c' s p := hc'P.meas.comp (measurable_id.prodMk measurable_const)
    have hctm : Measurable fun s => ct s p := hctP.meas.comp (measurable_id.prodMk measurable_const)
    have hctI : ∀ S, 0 ≤ S → IntervalIntegrable (fun s => ct s p) volume 0 S := by
      intro S hS
      have := intervalIntegrable_reflPlan (j := p.1.2) (a := p.1.1) hm hb hpos
        (hc'P.isPlan_sec p.1) (hcI S hS)
      rw [← hsec p.1] at this
      exact this
    have hdiffI : ∀ S, 0 ≤ S → IntervalIntegrable
        (fun s => exp (-M.R s) * (c' s p - ct s p)) volume 0 S := fun S hS =>
      ((hcI S hS).sub (hctI S hS)).continuousOn_mul M.continuous_R.neg.rexp.continuousOn
    obtain ⟨hg, hgle⟩ := integrableOn_Ici_of_bdd
      (g := fun s => exp (-M.R s) * (c' s p - ct s p)) (K := Δ)
      (fun s _ => mul_nonneg (exp_pos _).le (hnn s)) hdiffI hcutle
    -- no cut before `t₀`
    have hzero : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 t0 → c' s p - ct s p = 0 := by
      have h0 : ∫ τ in (0:ℝ)..t0, exp (-M.R τ) * (c' τ p - ct τ p) = 0 := by
        refine le_antisymm ?_ (intervalIntegral.integral_nonneg ht0 fun s _ =>
          mul_nonneg (exp_pos _).le (hnn s))
        rw [hcut t0 ht0]
        exact ellR_le hm hb le_rfl (hcI t0 ht0) hfe0 ⟨ht0, le_rfl⟩
      have h1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ht0
        (ae_of_all _ fun s => mul_nonneg (exp_pos _).le (hnn s)) (hdiffI t0 ht0)).mp h0
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at h1
      filter_upwards [h1] with s hs hsI
      have := hs hsI
      simp only [Pi.zero_apply] at this
      have he := exp_pos (-M.R s)
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' he.ne'
      · exact h'
    have hne0 : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
      have : (volume : Measure ℝ) {(0:ℝ)} = 0 := measure_singleton 0
      exact measure_eq_zero_iff_ae_notMem.mp this
    -- the bound by the cut at prices of date zero
    have hptw : ∀ᵐ s ∂(volume.restrict (Ici (0:ℝ))), exp (-(M.ρ * s)) * (c' s p - ct s p) ≤
        (M.l13_K13 * exp (-(M.ρ * t0) + M.R t0)) * (exp (-M.R s) * (c' s p - ct s p)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hzero,
        ae_restrict_of_ae hne0] with s hs hz hs0
      rcases le_or_gt s t0 with hst | hst
      · have hsI : s ∈ Ioc 0 t0 := ⟨lt_of_le_of_ne hs (Ne.symm hs0), hst⟩
        rw [hz hsI, mul_zero, mul_zero, mul_zero]
      · have hK := l13_exp_rho_R_le htail ht0 hst.le
        have e : exp (-(M.ρ * s)) = exp (-(M.ρ * s) + M.R s) * exp (-M.R s) := by
          rw [← exp_add]; congr 1; ring
        rw [e]
        have h1 : exp (-(M.ρ * s) + M.R s) * exp (-M.R s) ≤
            M.l13_K13 * exp (-(M.ρ * t0) + M.R t0) * exp (-M.R s) :=
          mul_le_mul_of_nonneg_right hK (exp_pos _).le
        have := mul_le_mul_of_nonneg_right h1 (hnn s)
        calc exp (-(M.ρ * s) + M.R s) * exp (-M.R s) * (c' s p - ct s p)
            ≤ M.l13_K13 * exp (-(M.ρ * t0) + M.R t0) * exp (-M.R s) * (c' s p - ct s p) := this
          _ = _ := by ring
    have hIρ : IntegrableOn (fun s => exp (-(M.ρ * s)) * (c' s p - ct s p)) (Ici 0) := by
      refine (hg.const_mul (M.l13_K13 * exp (-(M.ρ * t0) + M.R t0))).mono'
        ((by fun_prop : Measurable fun s : ℝ => exp (-(M.ρ * s))).mul
          (hc'm.sub hctm)).aestronglyMeasurable ?_
      filter_upwards [hptw] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hnn s))]
      exact hs
    -- `Δ ≤ ε e^{-R(t₀) + r̂ h} |E_p|`
    have hindIci : IntegrableOn (fun s => l13ind E s p) (Ioc t0 (t0 + h)) :=
      (hindI t0 (t0 + h)).1
    have hΔle : Δ ≤ ε * (exp (-M.R t0 + M.rhat * h) * ∫ s in Ici 0, l13ind E s p) := by
      rw [hΔdef]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have e1 : ∫ s in Ici 0, l13ind E s p = ∫ s in Ioc t0 (t0 + h), l13ind E s p := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
          (fun s (hs : s ∈ Ioc t0 (t0 + h)) => (show s ∈ Ici (0:ℝ) from le_trans ht0 hs.1.le))
        intro s hs
        rw [hEdef]; exact l13ind_E_eq_zero hs.2 p
      rw [e1, ← integral_const_mul]
      refine setIntegral_mono_on ?_ (hindIci.const_mul _) measurableSet_Ioc fun s hs => ?_
      · refine (hindIci.const_mul (exp (-M.R t0 + M.rhat * h))).mono'
          ((M.continuous_R.neg.rexp.measurable).mul (hindm.comp
            (measurable_id.prodMk measurable_const))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (l13ind_nonneg _ s p))]
        exact mul_le_mul_of_nonneg_right (l13_exp_neg_R_le_of_near ⟨hs.1.le, hs.2⟩)
          (l13ind_nonneg _ s p)
      · exact mul_le_mul_of_nonneg_right (l13_exp_neg_R_le_of_near ⟨hs.1.le, hs.2⟩)
          (l13ind_nonneg _ s p)
    refine ⟨fun σ hσ => ⟨hctI σ hσ, ?_⟩, hIρ, ?_⟩
    · change M.abar ≤ wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec ct p.1) σ p.2
      have hDg : M.Dt 0 = Dg M.r := funext fun σ => by rw [M.Dt0_eq]; rfl
      rw [hDg, hsec p.1]
      exact abar_le_wealth_reflPlan (Δ := 0) hm hb hpos (hc'P.isPlan_sec p.1) hσ hA.1 (hcI σ hσ)
        ⟨hσ, le_rfl⟩
    · calc ∫ s in Ici 0, exp (-(M.ρ * s)) * (c' s p - ct s p)
          ≤ ∫ s in Ici 0, (M.l13_K13 * exp (-(M.ρ * t0) + M.R t0)) *
              (exp (-M.R s) * (c' s p - ct s p)) :=
            setIntegral_mono_ae_restrict hIρ (hg.const_mul _) hptw
        _ = (M.l13_K13 * exp (-(M.ρ * t0) + M.R t0)) *
              ∫ s in Ici 0, exp (-M.R s) * (c' s p - ct s p) := integral_const_mul _ _
        _ ≤ (M.l13_K13 * exp (-(M.ρ * t0) + M.R t0)) *
              (ε * (exp (-M.R t0 + M.rhat * h) * ∫ s in Ici 0, l13ind E s p)) :=
            mul_le_mul_of_nonneg_left (le_trans hgle hΔle)
              (mul_nonneg l13_K13_pos.le (exp_pos _).le)
        _ = M.l13_K13 * exp (-(M.ρ * t0)) * exp (M.rhat * h) * ε * ∫ s in Ici 0, l13ind E s p := by
            have e : exp (-(M.ρ * t0) + M.R t0) * exp (-M.R t0 + M.rhat * h) =
                exp (-(M.ρ * t0)) * exp (M.rhat * h) := by
              rw [← exp_add, ← exp_add]; congr 1; ring
            calc M.l13_K13 * exp (-(M.ρ * t0) + M.R t0) *
                  (ε * (exp (-M.R t0 + M.rhat * h) * ∫ s in Ici 0, l13ind E s p))
                = M.l13_K13 * (exp (-(M.ρ * t0) + M.R t0) * exp (-M.R t0 + M.rhat * h)) * ε *
                    ∫ s in Ici 0, l13ind E s p := by ring
              _ = _ := by rw [e]; ring
  -- feasibility of the reflected deviation
  have hF : M.PFeasI ν ct := by
    filter_upwards [hpath] with p hp using hp.1
  obtain ⟨hpc, hic⟩ := M.JI_ne_bot hJb
  have hdisc := (M.discCons htail hsupp hc hf).1
  have hexpI : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1))) (M.pmeasI ν) :=
    M.integrable_exp_pmeasI
  have hposq : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < c q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hpc hγ] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  -- integrability of the pieces
  have hcutm : Measurable fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2) :=
    (measurable_fst.const_mul M.ρ).neg.exp.mul (hc'P.meas.sub hctP.meas)
  have hcutI : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2)) (M.pmeasI ν) := by
    refine (hdisc.add (hexpI.const_mul ε)).mono' hcutm.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    have hd0 : 0 ≤ c' q.1 q.2 - ct q.1 q.2 := by linarith [hle q.1 q.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le hd0)]
    have h1 : c' q.1 q.2 - ct q.1 q.2 ≤ c q.1 q.2 + ε := by
      rw [hc'eq]
      have := hctP.nonneg q.1 q.2
      have := l13ind_le_one E q.1 q.2
      nlinarith
    have he := exp_pos (-(M.ρ * q.1))
    calc exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2) ≤ exp (-(M.ρ * q.1)) * (c q.1 q.2 + ε) :=
          mul_le_mul_of_nonneg_left h1 he.le
      _ = exp (-(M.ρ * q.1)) * c q.1 q.2 + ε * exp (-(M.ρ * q.1)) := by ring
  have hfin : M.pmeasI ν E ≠ ⊤ := by
    have hsub : E ⊆ Ioc t0 (t0 + h) ×ˢ (univ : Set (IState × Path)) := by
      intro q hq; rw [hEdef] at hq; exact ⟨hq.1, trivial⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [pmeasI, Measure.prod_prod, measure_univ, mul_one]
    refine ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _)
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hindeq : (fun q : ℝ × (IState × Path) => l13ind E q.1 q.2) = E.indicator 1 := by
    funext q; rfl
  have hindI : Integrable (fun q : ℝ × (IState × Path) => l13ind E q.1 q.2) (M.pmeasI ν) := by
    rw [hindeq, integrable_indicator_iff hEm]
    exact integrableOn_const hfin
  have hk : 0 ≤ ε * (κ + ε) ^ (-M.γ) := mul_nonneg hε.le (rpow_nonneg (by linarith) _)
  have hindρI : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (ε * (κ + ε) ^ (-M.γ)) * l13ind E q.1 q.2) (M.pmeasI ν) := by
    refine (hindI.const_mul (ε * (κ + ε) ^ (-M.γ))).mono'
      ((((measurable_fst.const_mul M.ρ).neg.exp).mul_const _).mul hindm).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    obtain ⟨s, p⟩ := q
    simp only
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le hk)
      (l13ind_nonneg E s p))]
    by_cases hqE : (s, p) ∈ E
    · have hind : l13ind E s p = 1 := by unfold l13ind; rw [indicator_of_mem hqE]
      have hs : 0 < s := by rw [hEdef] at hqE; exact lt_of_le_of_lt ht0 hqE.1.1
      have he : exp (-(M.ρ * s)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ])
      rw [hind]; nlinarith
    · have hind : l13ind E s p = 0 := by unfold l13ind; rw [indicator_of_notMem hqE]
      rw [hind]; simp
  -- integrability of the payoffs
  have hprun'I : Integrable (M.prun c') (M.pmeasI ν) := by
    refine (hic.abs.add (hexpI.const_mul (|util M.γ ε| + |util M.γ (κ + ε)|))).mono'
      (M.measurable_prun hc'P.meas).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    obtain ⟨s, p⟩ := q
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have he := exp_pos (-(M.ρ * s))
    have hA : 0 ≤ (|util M.γ ε| + |util M.γ (κ + ε)|) * exp (-(M.ρ * s)) :=
      mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) he.le
    by_cases hqE : (s, p) ∈ E
    · have hind : l13ind E s p = 1 := by unfold l13ind; rw [indicator_of_mem hqE]
      have hq' : c' s p = c s p + ε := by rw [hc'eq, hind, mul_one]
      have hlt : c s p < κ := by rw [hEdef] at hqE; exact hqE.2
      have h0 := hc.nonneg s p
      have hu1 := util_mono M.hγ hε (show ε ≤ c s p + ε by linarith)
      have hu2 := util_mono M.hγ (show 0 < c s p + ε by linarith)
        (show c s p + ε ≤ κ + ε by linarith)
      have hb : |util M.γ (c s p + ε)| ≤ |util M.γ ε| + |util M.γ (κ + ε)| := by
        rw [abs_le]; constructor
        · linarith [neg_abs_le (util M.γ ε), abs_nonneg (util M.γ (κ + ε))]
        · linarith [le_abs_self (util M.γ (κ + ε)), abs_nonneg (util M.γ ε)]
      have e : M.prun c' (s, p) = exp (-(M.ρ * s)) * util M.γ (c s p + ε) := by
        unfold prun; simp only; rw [hq']
      rw [e, abs_mul, abs_of_pos he]
      have := mul_le_mul_of_nonneg_left hb he.le
      nlinarith [abs_nonneg (M.prun c (s, p))]
    · have hind : l13ind E s p = 0 := by unfold l13ind; rw [indicator_of_notMem hqE]
      have hq' : c' s p = c s p := by rw [hc'eq, hind, mul_zero, add_zero]
      have e : M.prun c' (s, p) = M.prun c (s, p) := by unfold prun; simp only; rw [hq']
      rw [e]; linarith
  have hutil : ∀ᵐ q ∂(M.pmeasI ν), M.prun c' q - M.zlo ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
      (c' q.1 q.2 - ct q.1 q.2)) ≤ M.prun ct q ∧ M.prun ct q ≤ M.prun c' q := by
    filter_upwards [hposq] with q hq
    have := l13_util_cut (M := M) (κ := κ) (t0 := t0) (h := h) hc hε q hq
    rw [← hEdef, ← hc'def, ← hctdef] at this
    exact this
  have hctI : Integrable (M.prun ct) (M.pmeasI ν) := by
    refine (hprun'I.abs.add (hcutI.const_mul (M.zlo ^ (-M.γ)))).mono'
      (M.measurable_prun hctP.meas).aestronglyMeasurable ?_
    filter_upwards [hutil] with q hq
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have hz : 0 ≤ M.zlo ^ (-M.γ) := rpow_nonneg M.zlo_pos.le _
    have hcut0 : 0 ≤ exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2) :=
      mul_nonneg (exp_pos _).le (by linarith [hle q.1 q.2])
    rw [abs_le]; constructor
    · have := neg_abs_le (M.prun c' q); nlinarith [hq.1]
    · have := le_abs_self (M.prun c' q); nlinarith [hq.2, mul_nonneg hz hcut0]
  have hpE : M.PPos (M.pmeasI ν) ct := by
    intro hγ
    filter_upwards [hpc hγ] with q hq
    have h1 : 0 < c' q.1 q.2 := by
      rw [hc'eq]; nlinarith [l13ind_nonneg E q.1 q.2]
    exact lt_of_lt_of_le (lt_min h1 M.zlo_pos) (hge q.1 q.2)
  -- optimality
  have hopt' := M.integral_prun_le_of_opt hJb hopt hctP hF hpE hctI
  -- the pointwise lower bound, integrated
  have hlow : ∀ᵐ q ∂(M.pmeasI ν), M.prun c q + exp (-(M.ρ * q.1)) * (ε * (κ + ε) ^ (-M.γ)) *
      l13ind E q.1 q.2 - M.zlo ^ (-M.γ) * (exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2)) ≤
      M.prun ct q := by
    filter_upwards [hposq, hutil] with q hq hu
    have := l13_util_gain (M := M) (κ := κ) (t0 := t0) (h := h) hc hε q hq
    rw [← hEdef, ← hc'def] at this
    linarith [hu.1]
  have hLI : Integrable (fun q : ℝ × (IState × Path) => M.prun c q +
      exp (-(M.ρ * q.1)) * (ε * (κ + ε) ^ (-M.γ)) * l13ind E q.1 q.2 -
      M.zlo ^ (-M.γ) * (exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2))) (M.pmeasI ν) :=
    (hic.add hindρI).sub (hcutI.const_mul _)
  have h1 := integral_mono_ae hLI hctI hlow
  have hA1 : Integrable (fun q : ℝ × (IState × Path) => M.prun c q +
      exp (-(M.ρ * q.1)) * (ε * (κ + ε) ^ (-M.γ)) * l13ind E q.1 q.2) (M.pmeasI ν) :=
    hic.add hindρI
  have hA2 : Integrable (fun q : ℝ × (IState × Path) =>
      M.zlo ^ (-M.γ) * (exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2))) (M.pmeasI ν) :=
    hcutI.const_mul _
  rw [integral_sub hA1 hA2, integral_add hic hindρI, integral_const_mul] at h1
  -- the gain
  obtain ⟨m, hmdef⟩ : ∃ m, m = ∫ q, l13ind E q.1 q.2 ∂(M.pmeasI ν) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hmdef]; exact integral_nonneg fun q => l13ind_nonneg E q.1 q.2
  have hgain : exp (-(M.ρ * (t0 + h))) * (ε * (κ + ε) ^ (-M.γ)) * m ≤
      ∫ q, exp (-(M.ρ * q.1)) * (ε * (κ + ε) ^ (-M.γ)) * l13ind E q.1 q.2 ∂(M.pmeasI ν) := by
    rw [hmdef, ← integral_const_mul]
    refine integral_mono (hindI.const_mul _) hindρI (fun q => ?_)
    obtain ⟨s, p⟩ := q
    simp only
    by_cases hqE : (s, p) ∈ E
    · have hind : l13ind E s p = 1 := by unfold l13ind; rw [indicator_of_mem hqE]
      have hs : s ≤ t0 + h := by rw [hEdef] at hqE; exact hqE.1.2
      have he : exp (-(M.ρ * (t0 + h))) ≤ exp (-(M.ρ * s)) :=
        exp_le_exp.mpr (by nlinarith [M.hρ])
      rw [hind]; nlinarith
    · have hind : l13ind E s p = 0 := by unfold l13ind; rw [indicator_of_notMem hqE]
      rw [hind]; simp
  -- the cost
  have hcost : ∫ q, exp (-(M.ρ * q.1)) * (c' q.1 q.2 - ct q.1 q.2) ∂(M.pmeasI ν) ≤
      M.l13_K13 * exp (-(M.ρ * t0)) * exp (M.rhat * h) * ε * m := by
    rw [pmeasI, integral_prod_symm _ hcutI]
    have hIp : Integrable (fun p => ∫ s in Ici 0, l13ind E s p) (M.popP ν) :=
      hindI.integral_prod_right
    have h2 := integral_mono_ae hcutI.integral_prod_right
      (hIp.const_mul (M.l13_K13 * exp (-(M.ρ * t0)) * exp (M.rhat * h) * ε))
      (hpath.mono fun p hp => hp.2.2)
    refine le_trans h2 (le_of_eq ?_)
    rw [integral_const_mul, hmdef, pmeasI, integral_prod_symm _ hindI]
  -- combine
  have hz : 0 ≤ M.zlo ^ (-M.γ) := rpow_nonneg M.zlo_pos.le _
  have e1 : exp (-(M.ρ * (t0 + h))) = exp (-(M.ρ * t0)) * exp (-(M.ρ * h)) := by
    rw [← exp_add]; congr 1; ring
  rw [e1] at hgain
  have hc2 := mul_le_mul_of_nonneg_left hcost hz
  have hkey : exp (-(M.ρ * t0)) * ε * ((κ + ε) ^ (-M.γ) * exp (-(M.ρ * h)) -
      M.zlo ^ (-M.γ) * M.l13_K13 * exp (M.rhat * h)) * m ≤ 0 := by
    nlinarith
  have hpos' : 0 < exp (-(M.ρ * t0)) * ε * ((κ + ε) ^ (-M.γ) * exp (-(M.ρ * h)) -
      M.zlo ^ (-M.γ) * M.l13_K13 * exp (M.rhat * h)) :=
    mul_pos (mul_pos (exp_pos _) hε) (by linarith)
  have hm00 : m = 0 := by
    by_contra hne
    have := mul_pos hpos' (lt_of_le_of_ne hm0 (Ne.symm hne))
    linarith
  have e : m = (M.pmeasI ν).real E := by rw [hmdef, hindeq, integral_indicator_one hEm]
  rw [hm00, measureReal_def] at e
  exact ((ENNReal.toReal_eq_zero_iff _).mp e.symm).resolve_right hfin

/-- For every `κ ∈ (0, c̲)` there are `ε, h > 0` with `z̲^{-γ} K e^{r̂ h} < (κ + ε)^{-γ} e^{-ρ h}`,
because `κ^{-γ} > c̲^{-γ} = z̲^{-γ} K`. -/
lemma l13_exists_eps (hκ : 0 < κ) (hκc : κ < M.l13_clow) :
    ∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧
      M.zlo ^ (-M.γ) * M.l13_K13 * exp (M.rhat * h) < (κ + ε) ^ (-M.γ) * exp (-(M.ρ * h)) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => (κ + 1 / ((n:ℝ) + 1)) ^ (-M.γ)) atTop (𝓝 (κ ^ (-M.γ))) := by
    have := (tendsto_const_nhds (x := κ)).add h0
    rw [add_zero] at this
    exact this.rpow_const (Or.inl hκ.ne')
  have h2 : Tendsto (fun n : ℕ => exp (-(M.ρ * (1 / ((n:ℝ) + 1))))) atTop (𝓝 1) := by
    have := ((h0.const_mul M.ρ).neg).rexp
    simpa using this
  have h3 : Tendsto (fun n : ℕ => exp (M.rhat * (1 / ((n:ℝ) + 1)))) atTop (𝓝 1) := by
    have := (h0.const_mul M.rhat).rexp
    simpa using this
  have hlim := (h1.mul h2).sub (h3.const_mul (M.zlo ^ (-M.γ) * M.l13_K13))
  rw [mul_one, mul_one] at hlim
  have hpos : 0 < κ ^ (-M.γ) - M.zlo ^ (-M.γ) * M.l13_K13 := by
    rw [← l13_clow_rpow]
    have := rpow_lt_rpow_of_neg (z := -M.γ) hκ hκc (by linarith [M.hγ])
    linarith
  obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hpos)).exists
  refine ⟨1 / ((n:ℝ) + 1), 1 / ((n:ℝ) + 1), by positivity, by positivity, ?_⟩
  have : 0 < (κ + 1 / ((n:ℝ) + 1)) ^ (-M.γ) * exp (-(M.ρ * (1 / ((n:ℝ) + 1)))) -
      M.zlo ^ (-M.γ) * M.l13_K13 * exp (M.rhat * (1 / ((n:ℝ) + 1))) := hn
  linarith

/-- Almost every date of `pmeasI` is positive. -/
lemma l13_ae_pos {ν : Measure IState} [IsProbabilityMeasure ν] :
    ∀ᵐ q ∂(M.pmeasI ν), 0 < q.1 := by
  have h0 : M.pmeasI ν {q | q.1 ≤ 0} = 0 := by
    have e : {q : ℝ × (IState × Path) | q.1 ≤ 0} = Iic 0 ×ˢ (univ : Set (IState × Path)) := by
      ext q; simp
    rw [e, pmeasI, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ici,
      Icc_self, measure_singleton, zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with q hq
  simpa using hq

/-- **Step 1 of the proof of Lemma 13.** Optimal consumption is at least `c̲ = z̲ K^{-1/γ}` at
almost every date and for almost every household. -/
theorem l13_step1 (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), M.l13_clow ≤ c q.1 q.2 := by
  -- below every `κ < c̲`
  have hκ : ∀ κ, 0 < κ → κ < M.l13_clow → ∀ᵐ q ∂(M.pmeasI ν), κ ≤ c q.1 q.2 := by
    intro κ hκ0 hκc
    obtain ⟨ε, h, hε, hh, hB⟩ := l13_exists_eps (M := M) hκ0 hκc
    have hnull : ∀ k : ℕ, M.pmeasI ν (l13E c κ (k * h) h) = 0 := fun k =>
      l13_null htail hsupp hc hf hJb hopt hκ0 (by positivity) hε hB
    have hU : M.pmeasI ν (⋃ k : ℕ, l13E c κ (k * h) h) = 0 := measure_iUnion_null hnull
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hU, l13_ae_pos] with q hq1 hpos
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, q.1 ∈ Ioc (k * h) (k * h + h) := by
      have hx : 0 < q.1 / h := div_pos hpos hh
      obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈q.1 / h⌉₊ := ⟨_, rfl⟩
      have hn1 : 1 ≤ n := by
        rw [hn]; exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
      have h1 : q.1 / h ≤ n := by rw [hn]; exact Nat.le_ceil _
      have h2 : (n:ℝ) < q.1 / h + 1 := by rw [hn]; exact Nat.ceil_lt_add_one hx.le
      rw [div_le_iff₀ hh] at h1
      have h3 : (n:ℝ) - 1 < q.1 / h := by linarith
      rw [lt_div_iff₀ hh] at h3
      refine ⟨n - 1, ?_, ?_⟩
      · rw [Nat.cast_sub hn1, Nat.cast_one]; linarith
      · rw [Nat.cast_sub hn1, Nat.cast_one]; nlinarith
    exact hq1 (mem_iUnion.mpr ⟨k, hk, hlt⟩)
  -- let `κ` rise to `c̲`
  have hall : ∀ᵐ q ∂(M.pmeasI ν), ∀ n : ℕ,
      M.l13_clow * (1 - 1 / 2 * (1 / ((n:ℝ) + 1))) ≤ c q.1 q.2 := by
    rw [ae_all_iff]
    intro n
    have h1 : 0 < 1 / ((n:ℝ) + 1) := by positivity
    have h2 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hcl := l13_clow_pos (M := M)
    exact hκ _ (mul_pos hcl (by linarith)) (by nlinarith)
  filter_upwards [hall] with q hq
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ => M.l13_clow * (1 - 1 / 2 * (1 / ((n:ℝ) + 1)))) atTop
      (𝓝 (M.l13_clow * (1 - 1 / 2 * 0))) :=
    (tendsto_const_nhds.sub (h0.const_mul _)).const_mul _
  rw [mul_zero, sub_zero, mul_one] at hlim
  exact le_of_tendsto' hlim hq

end Null

end Model

end MFG.Household
