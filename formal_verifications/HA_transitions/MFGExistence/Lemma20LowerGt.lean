import MFGExistence.Lemma7

/-!
# Lemma 20, the lower bound (15) with `γ > 1`

With `γ > 1` the value of the future is negative, and the scaling argument needs the bound
`∫_τ^∞ e^{-ρs} c^{1-γ} ≤ e^{-ρτ} m_r(τ)^{-γ} (a(τ) - a̲)^{1-γ}`, i.e. the second fact of the
paper's proof: the future of the optimal plan is worth at least that of a household without income
(`Q ≥ v⁰`). It follows from the deviation that switches, at a date `τ` and on the households of
`E` at `τ`, to the consumption `m_r(τ) (a(τ) - a̲) ψ_τ(s)` of a household without income
(`swDev`): this plan is feasible because its present value at `τ` is wealth above the limit, and
optimality bounds its payoff.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal
open Classical

namespace Model

variable {M : Model}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {η K2 : ℝ}

/-- **The switching deviation**: from date `τ` on, the households of `E` at `τ` consume as a
household without income with wealth `a(τ) - a̲` above the limit. -/
noncomputable def swDev (M : Model) (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ)
    (τ s : ℝ) (p : IState × Path) : ℝ :=
  if τ < s ∧ (τ, p) ∈ E then M.mr τ * (M.pw c τ p - M.abar) * M.psi τ s else c s p

lemma swDev_of_le {τ s : ℝ} (hs : s ≤ τ) (p : IState × Path) : M.swDev E c τ s p = c s p := by
  unfold swDev; rw [if_neg (fun h => absurd h.1 (not_lt.mpr hs))]

lemma swDev_of_notMem {τ s : ℝ} {p : IState × Path} (hp : (τ, p) ∉ E) :
    M.swDev E c τ s p = c s p := by
  unfold swDev; rw [if_neg (fun h => hp h.2)]

lemma swDev_of_mem {τ s : ℝ} (hs : τ < s) {p : IState × Path} (hp : (τ, p) ∈ E) :
    M.swDev E c τ s p = M.mr τ * (M.pw c τ p - M.abar) * M.psi τ s := by
  unfold swDev; rw [if_pos ⟨hs, hp⟩]

/-- The switching deviation is a plan. -/
theorem isPPlan_swDev (hE : M.LowSet c M.abar η K2 E) (hc : IsPPlan c) {τ : ℝ}
    (hτ : 0 ≤ τ) : IsPPlan (M.swDev E c τ) where
  meas := by
    have hpw := M.measurable_pw_joint hc.meas
    have hset : MeasurableSet {q : ℝ × (IState × Path) | τ < q.1 ∧ (τ, q.2) ∈ E} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (hE.meas.preimage (measurable_const.prodMk measurable_snd))
    have hpwτ : Measurable fun q : ℝ × (IState × Path) => M.pw c τ q.2 := by
      have hτp : Measurable fun q : ℝ × (IState × Path) => ((τ, q.2) : ℝ × (IState × Path)) :=
        measurable_const.prodMk measurable_snd
      have := hpw.comp hτp
      simpa only [Function.comp_def] using this
    have e : Function.uncurry (M.swDev E c τ) = fun q =>
        if τ < q.1 ∧ (τ, q.2) ∈ E then M.mr τ * (M.pw c τ q.2 - M.abar) * M.psi τ q.1
        else c q.1 q.2 := by
      funext q; rfl
    rw [e]
    refine Measurable.ite hset ?_ hc.meas
    exact (measurable_const.mul (hpwτ.sub measurable_const)).mul
      ((M.continuous_gE.measurable.comp measurable_fst).sub measurable_const).exp
  nonneg := by
    intro s p
    unfold swDev
    split_ifs with h
    · have hb := (hE.wealth _ h.2).1
      exact mul_nonneg (mul_nonneg (mr_nonneg _) (by linarith [hE.pos])) (M.psi_pos τ s).le
    · exact hc.nonneg s p
  adapted := by
    intro σ hσ x ω ω' hn hn' hs
    unfold swDev
    by_cases hστ : τ < σ
    · have hs' := sameHist_mono hs hστ.le
      have hmem := hE.adapted τ hτ x ω ω' hn hn' hs'
      by_cases hq : (τ, (x, ω)) ∈ E
      · rw [if_pos ⟨hστ, hq⟩, if_pos ⟨hστ, hmem.mp hq⟩, M.pw_adapted hc hτ x hn hn' hs']
      · rw [if_neg (fun h => hq h.2), if_neg (fun h => hq (hmem.mpr h.2)),
          hc.adapted σ hσ x ω ω' hn hn' hs]
    · rw [if_neg (fun h => hστ h.1), if_neg (fun h => hστ h.1),
        hc.adapted σ hσ x ω ω' hn hn' hs]

/-- Wealth above a base from a date `τ`:
`e^{-R(τ,σ)} (a(σ) - β) = (a(τ) - β) + ∫_τ^σ e^{-R(τ,s)} (y + r β - c)`. -/
lemma pw_base_from (M : Model) (c' : ℝ → IState × Path → ℝ) (p : IState × Path) (β : ℝ)
    {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hI : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => c' s p) volume 0 t) :
    exp (-(M.R σ - M.R τ)) * (M.pw c' σ p - β) = (M.pw c' τ p - β) +
      ∫ s in τ..σ, exp (-(M.R s - M.R τ)) * (M.y (state p.1.2 s p.2) + M.r s * β - c' s p) := by
  have hR := M.continuous_R.neg.rexp
  have hz : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => exp (-M.R s) *
      (M.y (state p.1.2 s p.2) + M.r s * β - c' s p)) volume 0 t := by
    intro t ht
    have h1 := M.intervalIntegrable_ey p.1.2 p.2 0 t
    have h2 : IntervalIntegrable (fun s => M.r s * exp (-M.R s)) volume 0 t :=
      (M.intervalIntegrable_r 0 t).mul_continuousOn hR.continuousOn
    have h3 : IntervalIntegrable (fun s => exp (-M.R s) * c' s p) volume 0 t :=
      (hI t ht).continuousOn_mul hR.continuousOn
    refine ((h1.add (h2.const_mul β)).sub h3).congr (fun s _ => ?_)
    ring
  have hbσ := M.pw_base c' p β σ (hI σ hσ)
  have hbτ := M.pw_base c' p β τ (hI τ hτ)
  have hsub := intervalIntegral.integral_interval_sub_left (hz σ hσ) (hz τ hτ)
  have e1 : ∫ s in τ..σ, exp (-(M.R s - M.R τ)) *
      (M.y (state p.1.2 s p.2) + M.r s * β - c' s p) = exp (M.R τ) *
        ∫ s in τ..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) + M.r s * β - c' s p) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s
    rw [show -(M.R s - M.R τ) = M.R τ + -M.R s by ring, exp_add]; ring
  rw [e1, ← hsub]
  rw [show -(M.R σ - M.R τ) = M.R τ + -M.R σ by ring, exp_add]
  have : exp (M.R τ) * exp (-M.R τ) = 1 := by rw [← exp_add]; simp
  linear_combination exp (M.R τ) * hbσ - exp (M.R τ) * hbτ + (M.pw c' τ p - β) * this

/-- **The switching deviation keeps wealth above the limit.** -/
theorem pfeasI_swDev (htail : M.Tail) (hE : M.LowSet c M.abar η K2 E) (hc : IsPPlan c)
    {τ : ℝ} (hτ : τ ∈ Icc 0 M.T) {ν : Measure IState} (hf : M.PFeasI ν c) :
    M.PFeasI ν (M.swDev E c τ) := by
  have hm := mr_pos htail hτ
  have hpsiI := integrableOn_psi htail hτ
  filter_upwards [hf] with p hp
  have hI : ∀ t, 0 ≤ t → IntervalIntegrable (fun s => M.swDev E c τ s p) volume 0 t := by
    intro t ht
    by_cases hq : (τ, p) ∈ E
    · have hbd : IntervalIntegrable (fun s => c s p + M.mr τ * (M.pw c τ p - M.abar) *
          M.psi τ s) volume 0 t :=
        (hp t ht).1.add ((continuous_const.mul ((M.continuous_gE.sub
          continuous_const).rexp)).intervalIntegrable _ _)
      refine hbd.mono_fun ((isPPlan_swDev hE hc hτ.1).meas.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
      have h0 := (isPPlan_swDev hE hc hτ.1).nonneg s p
      have hb := (hE.wealth _ hq).1
      have hk : 0 ≤ M.mr τ * (M.pw c τ p - M.abar) * M.psi τ s :=
        mul_nonneg (mul_nonneg hm.le (by linarith [hE.pos])) (M.psi_pos τ s).le
      show ‖M.swDev E c τ s p‖ ≤ ‖c s p + M.mr τ * (M.pw c τ p - M.abar) * M.psi τ s‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0,
        abs_of_nonneg (add_nonneg (hc.nonneg s p) hk)]
      unfold swDev
      split_ifs <;> linarith [hc.nonneg s p]
    · exact (hp t ht).1.congr (fun s _ => (swDev_of_notMem hq).symm)
  intro σ hσ
  refine ⟨hI σ hσ, ?_⟩
  -- wealth up to `τ` is the optimal wealth
  have hpwτ : ∀ t ∈ Icc 0 τ, M.pw (M.swDev E c τ) t p = M.pw c t p := by
    intro t ht
    rw [M.pw_eq, M.pw_eq]
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    show exp (-M.R s) * (M.y (state p.1.2 s p.2) - M.swDev E c τ s p) =
      exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p)
    rw [swDev_of_le (le_trans hs.2 ht.2)]
  by_cases hστ : σ ≤ τ
  · rw [hpwτ σ ⟨hσ, hστ⟩]; exact (hp σ hσ).2
  push Not at hστ
  by_cases hq : (τ, p) ∈ E
  · have hb := (hE.wealth _ hq).1
    have hB0 : 0 ≤ M.pw c τ p - M.abar := by linarith [hE.pos]
    have hid := M.pw_base_from (M.swDev E c τ) p M.abar hτ.1 hσ hI
    rw [hpwτ τ ⟨hτ.1, le_rfl⟩] at hid
    have hR := (M.continuous_R.sub (continuous_const (y := M.R τ))).neg.rexp
    have hIψ : IntegrableOn (fun s => exp (-(M.R s - M.R τ)) * M.psi τ s) (Ioc τ σ) :=
      hpsiI.mono_set Ioc_subset_Ioi_self
    have hIrhs : IntegrableOn (fun s => exp (-(M.R s - M.R τ)) *
        (M.y (state p.1.2 s p.2) + M.r s * M.abar - M.swDev E c τ s p)) (Ioc τ σ) := by
      have h1 := (hI τ hτ.1).symm.trans (hI σ hσ)
      have h2 := M.intervalIntegrable_ey p.1.2 p.2 τ σ
      have h3 : IntervalIntegrable (fun s => M.r s) volume τ σ := M.intervalIntegrable_r τ σ
      have h4 : IntervalIntegrable (fun s => exp (-(M.R s - M.R τ)) *
          (M.y (state p.1.2 s p.2) + M.r s * M.abar - M.swDev E c τ s p)) volume τ σ := by
        refine (((h2.const_mul (exp (M.R τ))).add ((h3.mul_continuousOn hR.continuousOn).const_mul
          M.abar)).sub (h1.continuousOn_mul hR.continuousOn)).congr (fun s _ => ?_)
        show exp (M.R τ) * (exp (-M.R s) * M.y (state p.1.2 s p.2)) +
          M.abar * (M.r s * exp (-(M.R s - M.R τ))) -
            exp (-(M.R s - M.R τ)) * M.swDev E c τ s p = _
        rw [show -(M.R s - M.R τ) = M.R τ + -M.R s by ring, exp_add]; ring
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hστ.le).mp h4
    have hlow : ∫ s in Ioc τ σ, -(M.mr τ * (M.pw c τ p - M.abar)) *
        (exp (-(M.R s - M.R τ)) * M.psi τ s) ≤ ∫ s in Ioc τ σ, exp (-(M.R s - M.R τ)) *
          (M.y (state p.1.2 s p.2) + M.r s * M.abar - M.swDev E c τ s p) := by
      refine setIntegral_mono_on (hIψ.const_mul _) hIrhs measurableSet_Ioc (fun s hs => ?_)
      rw [swDev_of_mem hs.1 hq]
      have hz := (M.dispInc_pos (state p.1.2 s p.2) (M.hr_hi s)).le
      have he := exp_pos (-(M.R s - M.R τ))
      nlinarith [mul_nonneg he.le hz]
    have hψle : ∫ s in Ioc τ σ, exp (-(M.R s - M.R τ)) * M.psi τ s ≤ (M.mr τ)⁻¹ := by
      rw [← M.integral_psi τ]
      exact setIntegral_mono_set hpsiI (ae_of_all _ fun s => mul_nonneg (exp_pos _).le
        (M.psi_pos τ s).le) (ae_of_all _ fun s hs => Ioc_subset_Ioi_self hs)
    rw [integral_const_mul] at hlow
    rw [intervalIntegral.integral_of_le hστ.le] at hid
    have hkey : 0 ≤ exp (-(M.R σ - M.R τ)) * (M.pw (M.swDev E c τ) σ p - M.abar) := by
      rw [hid]
      have h1 := mul_le_mul_of_nonneg_left hψle (mul_nonneg hm.le hB0)
      have e : M.mr τ * (M.pw c τ p - M.abar) * (M.mr τ)⁻¹ = M.pw c τ p - M.abar := by
        field_simp
      rw [e] at h1
      nlinarith
    have := (mul_nonneg_iff_of_pos_left (exp_pos _)).mp hkey
    linarith
  · have hpw_eq : M.pw (M.swDev E c τ) σ p = M.pw c σ p := by
      rw [M.pw_eq, M.pw_eq]
      congr 2
      refine intervalIntegral.integral_congr fun s _ => ?_
      show exp (-M.R s) * (M.y (state p.1.2 s p.2) - M.swDev E c τ s p) =
        exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p)
      rw [swDev_of_notMem hq]
    rw [hpw_eq]; exact (hp σ hσ).2

/-- The value of consuming as a household without income from `τ`, with wealth `B` above the
limit: `∫_τ^∞ e^{-ρs} u(m_r(τ) B ψ_τ(s)) ds = e^{-ρτ} m_r(τ)^{-γ} B^{1-γ}/(1-γ)`. -/
lemma integral_util_profile (htail : M.Tail) (hγ1 : M.γ ≠ 1) {τ : ℝ} (hτ : τ ∈ Icc 0 M.T)
    {B : ℝ} (hB : 0 ≤ B) :
    IntegrableOn (fun s => exp (-(M.ρ * s)) * util M.γ (M.mr τ * B * M.psi τ s)) (Ioi τ) ∧
      ∫ s in Ioi τ, exp (-(M.ρ * s)) * util M.γ (M.mr τ * B * M.psi τ s) =
        exp (-(M.ρ * τ)) * (M.mr τ ^ (-M.γ) * B ^ (1 - M.γ)) / (1 - M.γ) := by
  have hm := mr_pos htail hτ
  have hmB : 0 ≤ M.mr τ * B := mul_nonneg hm.le hB
  have hg : (1 - M.γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
  have e : ∀ s, exp (-(M.ρ * s)) * util M.γ (M.mr τ * B * M.psi τ s) =
      (M.mr τ * B) ^ (1 - M.γ) * exp (-(M.ρ * τ)) / (1 - M.γ) * exp (-(M.Th s - M.Th τ)) := by
    intro s
    rw [util_ne_one hγ1, Real.mul_rpow hmB (M.psi_pos τ s).le]
    have := M.exp_rho_psi_one_sub τ s
    field_simp
    linear_combination (M.mr τ * B) ^ (1 - M.γ) * this
  simp_rw [e]
  refine ⟨(integrableOn_exp_Th htail hτ).const_mul _, ?_⟩
  rw [integral_const_mul, M.integral_exp_Th τ, Real.mul_rpow hm.le hB,
    ← rpow_neg_mul_self (γ := M.γ) hm]
  field_simp

/-- **The future is worth at least that of a household without income** (`γ > 1`), at a date
`τ ∈ [0, T]`, on the households of `E` at `τ`. -/
theorem tail_switch_date (htail : M.Tail) (hγ : 1 < M.γ) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0) (hE : M.LowSet c M.abar η K2 E)
    (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν)
    {τ : ℝ} (hτ : τ ∈ Icc 0 M.T) :
    Integrable (fun p => E.indicator (M.tailC c) (τ, p)) (M.popP ν) ∧
    ∫ p, E.indicator (M.tailC c) (τ, p) ∂(M.popP ν) ≤
      ∫ p, E.indicator (fun q => exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) *
        (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ))) (τ, p) ∂(M.popP ν) := by
  obtain ⟨hp, hi⟩ := M.JI_ne_bot hJb
  have hγ1 : M.γ ≠ 1 := ne_of_gt hγ
  have hg : 1 - M.γ < 0 := by linarith
  have hm := mr_pos htail hτ
  have hP := isPPlan_swDev hE hc hτ.1
  have hF := pfeasI_swDev htail hE hc hτ hf
  have hpos := hp hγ.le
  -- integrability of the payoff of the deviation
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = (M.mr τ * η) ^ (1 - M.γ) * exp (-(M.ρ * τ)) / (M.γ - 1) :=
    ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by
    rw [hK']; exact div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos hm hE.pos).le _)
      (exp_pos _).le) (by linarith)
  have hFi : Integrable (fun q : ℝ × (IState × Path) =>
      (Ioi τ).indicator (fun s => K' * exp (-(M.Th s - M.Th τ))) q.1) (M.pmeasI ν) := by
    have h1 : Integrable ((Ioi τ).indicator fun s => K' * exp (-(M.Th s - M.Th τ)))
        (volume.restrict (Ici (0:ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi,
        show Ioi τ ∩ Ici (0:ℝ) = Ioi τ by
          ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
          exact ⟨fun h => h.1, fun h => ⟨h, le_trans hτ.1 (le_of_lt h)⟩⟩]
      exact (integrableOn_exp_Th htail hτ).const_mul K'
    exact h1.comp_fst (M.popP ν)
  have hiS : Integrable (M.prun (M.swDev E c τ)) (M.pmeasI ν) := by
    refine Integrable.mono' (hi.abs.add hFi) (M.measurable_prun hP.meas).aestronglyMeasurable ?_
    filter_upwards [hpos] with q hq
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    by_cases hsw : τ < q.1 ∧ (τ, q.2) ∈ E
    · have hb := (hE.wealth _ hsw.2).1
      have hB : 0 < M.pw c τ q.2 - M.abar := lt_of_lt_of_le hE.pos hb
      have e1 : M.prun (M.swDev E c τ) q = (M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) *
          exp (-(M.ρ * τ)) / (1 - M.γ) * exp (-(M.Th q.1 - M.Th τ)) := by
        simp only [prun]
        rw [swDev_of_mem hsw.1 hsw.2, util_ne_one hγ1,
          Real.mul_rpow (mul_pos hm hB).le (M.psi_pos τ q.1).le]
        have := M.exp_rho_psi_one_sub τ q.1
        rw [show (M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) * M.psi τ q.1 ^ (1 - M.γ) /
          (1 - M.γ) = (M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) / (1 - M.γ) *
            M.psi τ q.1 ^ (1 - M.γ) by ring]
        rw [show exp (-(M.ρ * q.1)) * ((M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) /
          (1 - M.γ) * M.psi τ q.1 ^ (1 - M.γ)) = (M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) /
            (1 - M.γ) * (exp (-(M.ρ * q.1)) * M.psi τ q.1 ^ (1 - M.γ)) by ring, this]
        ring
      rw [e1, indicator_of_mem (mem_Ioi.mpr hsw.1)]
      have hle : (M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) ≤ (M.mr τ * η) ^ (1 - M.γ) :=
        Real.rpow_le_rpow_of_nonpos (mul_pos hm hE.pos)
          (mul_le_mul_of_nonneg_left hb hm.le) hg.le
      have hX : 0 ≤ (M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) :=
        Real.rpow_nonneg (mul_pos hm hB).le _
      have hval : |(M.mr τ * (M.pw c τ q.2 - M.abar)) ^ (1 - M.γ) * exp (-(M.ρ * τ)) /
          (1 - M.γ) * exp (-(M.Th q.1 - M.Th τ))| ≤ K' * exp (-(M.Th q.1 - M.Th τ)) := by
        rw [abs_mul, abs_div, abs_of_neg hg, abs_of_pos (exp_pos _), abs_mul,
          abs_of_nonneg hX, abs_of_pos (exp_pos _), hK']
        have he := exp_pos (-(M.Th q.1 - M.Th τ))
        have he2 := exp_pos (-(M.ρ * τ))
        rw [show -(1 - M.γ) = M.γ - 1 by ring]
        have hγ' : 0 < M.γ - 1 := by linarith
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hγ']
        nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg he2.le he.le)]
      linarith [abs_nonneg (M.prun c q)]
    · have e1 : M.prun (M.swDev E c τ) q = M.prun c q := by
        simp only [prun]
        unfold swDev
        rw [if_neg hsw]
      rw [e1]
      have : 0 ≤ (Ioi τ).indicator (fun s => K' * exp (-(M.Th s - M.Th τ))) q.1 :=
        indicator_nonneg (fun s _ => mul_nonneg hK'0 (exp_pos _).le) _
      linarith
  have hPos : M.PPos (M.pmeasI ν) (M.swDev E c τ) := by
    intro _
    filter_upwards [hpos] with q hq
    unfold swDev
    split_ifs with hsw
    · have hb := (hE.wealth _ hsw.2).1
      exact mul_pos (mul_pos hm (lt_of_lt_of_le hE.pos hb)) (M.psi_pos τ q.1)
    · exact hq
  have hopt' := integral_prun_le_of_opt hJb hopt hP hF hPos hiS
  -- the difference of payoffs, household by household
  have hDi : Integrable (fun q => M.prun (M.swDev E c τ) q - M.prun c q) (M.pmeasI ν) :=
    hiS.sub hi
  have hDi' : Integrable (fun q => M.prun (M.swDev E c τ) q - M.prun c q)
      ((volume.restrict (Ici (0:ℝ))).prod (M.popP ν)) := hDi
  have hi' : Integrable (M.prun c) ((volume.restrict (Ici (0:ℝ))).prod (M.popP ν)) := hi
  obtain ⟨Bp, hBp⟩ : ∃ Bp : IState × Path → ℝ, Bp = fun p => M.pw c τ p - M.abar := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : IState × Path → ℝ, Φ = fun p => E.indicator (fun q =>
      (exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ)) -
        M.tailC c q) / (1 - M.γ)) (τ, p) := ⟨_, rfl⟩
  have hsec := hi'.prod_left_ae
  have hinner : ∀ᵐ p ∂(M.popP ν), ∫ s in Ici (0:ℝ), (M.prun (M.swDev E c τ) (s, p) -
      M.prun c (s, p)) = Φ p := by
    filter_upwards [hsec] with p hp
    rw [hΦ]
    by_cases hq : (τ, p) ∈ E
    · simp only [indicator_of_mem hq]
      have hb := (hE.wealth _ hq).1
      have hB : 0 ≤ M.pw c τ p - M.abar := by linarith [hE.pos]
      obtain ⟨hprI, hprV⟩ := integral_util_profile htail hγ1 hτ hB
      have hp' : IntegrableOn (fun s => M.prun c (s, p)) (Ici 0) := hp
      have hpc : IntegrableOn (fun s => M.prun c (s, p)) (Ioi τ) :=
        hp'.mono_set (fun s hs => mem_Ici.mpr (le_trans hτ.1 (le_of_lt hs)))
      have e1 : (fun s => M.prun (M.swDev E c τ) (s, p) - M.prun c (s, p)) =
          (Ioi τ).indicator (fun s => exp (-(M.ρ * s)) *
            util M.γ (M.mr τ * (M.pw c τ p - M.abar) * M.psi τ s) - M.prun c (s, p)) := by
        funext s
        by_cases hs : τ < s
        · rw [indicator_of_mem (mem_Ioi.mpr hs)]
          simp only [prun]
          rw [swDev_of_mem hs hq]
        · rw [indicator_of_notMem (fun h => hs (mem_Ioi.mp h))]
          simp only [prun]
          rw [swDev_of_le (not_lt.mp hs), sub_self]
      have hset : Ioi τ ∩ Ici (0:ℝ) = Ioi τ := by
        ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
        exact ⟨fun h => h.1, fun h => ⟨h, le_trans hτ.1 (le_of_lt h)⟩⟩
      rw [e1, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hset, integral_sub hprI hpc, hprV]
      -- the value of the future
      have htail_eq : M.tailC c (τ, p) = (1 - M.γ) * ∫ s in Ioi τ, M.prun c (s, p) := by
        unfold tailC
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
        simp only [prun]
        rw [← one_sub_mul_util hγ1]; ring
      rw [htail_eq]
      have hg' : (1 - M.γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
      field_simp
    · simp only [indicator_of_notMem hq]
      have e1 : (fun s => M.prun (M.swDev E c τ) (s, p) - M.prun c (s, p)) = fun _ => 0 := by
        funext s
        simp only [prun]
        rw [swDev_of_notMem hq, sub_self]
      rw [e1, integral_zero]
  have hΦi : Integrable Φ (M.popP ν) :=
    hDi'.integral_prod_right.congr hinner
  have hΦle : ∫ p, Φ p ∂(M.popP ν) ≤ 0 := by
    have h1 : ∫ q, (M.prun (M.swDev E c τ) q - M.prun c q) ∂(M.pmeasI ν) ≤ 0 := by
      rw [integral_sub hiS hi]; linarith
    rw [pmeasI, integral_prod_symm _ hDi'] at h1
    rwa [integral_congr_ae hinner] at h1
  -- the bound on the households of `E` at `τ`
  obtain ⟨V, hV⟩ : ∃ V : IState × Path → ℝ, V = fun p => E.indicator (fun q =>
      exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ))) (τ, p) :=
    ⟨_, rfl⟩
  have hVm : Measurable V := by
    rw [hV]
    have hpw := M.measurable_pw_joint hc.meas
    have hτp : Measurable fun p : IState × Path => ((τ, p) : ℝ × (IState × Path)) :=
      measurable_const.prodMk measurable_id
    exact ((((measurable_fst.const_mul M.ρ).neg.exp).mul (((M.measurable_mr.comp
      measurable_fst).pow_const _).mul ((hpw.sub measurable_const).pow_const _))).indicator
        hE.meas).comp hτp
  have hVb : ∀ p, |V p| ≤ M.mr τ ^ (-M.γ) * η ^ (1 - M.γ) := by
    intro p
    rw [hV]
    by_cases hq : (τ, p) ∈ E
    · simp only [indicator_of_mem hq]
      have hb := (hE.wealth _ hq).1
      have hB : 0 < M.pw c τ p - M.abar := lt_of_lt_of_le hE.pos hb
      have h1 : (M.pw c τ p - M.abar) ^ (1 - M.γ) ≤ η ^ (1 - M.γ) :=
        Real.rpow_le_rpow_of_nonpos hE.pos hb hg.le
      have hc1 : exp (-(M.ρ * τ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
      rw [abs_of_nonneg (by positivity)]
      calc exp (-(M.ρ * τ)) * (M.mr τ ^ (-M.γ) * (M.pw c τ p - M.abar) ^ (1 - M.γ))
          ≤ 1 * (M.mr τ ^ (-M.γ) * η ^ (1 - M.γ)) :=
            mul_le_mul hc1 (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hm.le _))
              (by positivity) zero_le_one
        _ = _ := one_mul _
    · simp only [indicator_of_notMem hq, abs_zero]
      exact mul_nonneg (Real.rpow_nonneg hm.le _) (Real.rpow_nonneg hE.pos.le _)
  have hVi : Integrable V (M.popP ν) :=
    Integrable.of_bound hVm.aestronglyMeasurable _ (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hVb p)
  have hid : ∀ p, E.indicator (M.tailC c) (τ, p) = V p - (1 - M.γ) * Φ p := by
    intro p
    rw [hV, hΦ]
    have hg' : (1 - M.γ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ1)
    by_cases hq : (τ, p) ∈ E
    · simp only [indicator_of_mem hq]; field_simp; ring
    · simp only [indicator_of_notMem hq]; ring
  have hΦi' : Integrable (fun p => (1 - M.γ) * Φ p) (M.popP ν) := hΦi.const_mul _
  have hTi : Integrable (fun p => E.indicator (M.tailC c) (τ, p)) (M.popP ν) := by
    have : (fun p => E.indicator (M.tailC c) (τ, p)) = fun p => V p - (1 - M.γ) * Φ p := by
      funext p; exact hid p
    rw [this]; exact hVi.sub hΦi'
  refine ⟨hTi, ?_⟩
  simp_rw [hid]
  rw [integral_sub hVi hΦi', integral_const_mul]
  rw [← hV]
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hg.le hΦle]

/-- **The future is worth at least that of a household without income on `E`** (`γ > 1`):
`E ∫_E ∫_τ^∞ e^{-ρs} c^{1-γ} ≤ E ∫_E e^{-ρτ} m_r^{-γ} (a - a̲)^{1-γ}`. -/
theorem tail_switch (htail : M.Tail) (hγ : 1 < M.γ) {ν : Measure IState}
    [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0) (hE : M.LowSet c M.abar η K2 E)
    (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∫ q, E.indicator (M.tailC c) q ∂(M.pmeasI ν) ≤
      ∫ q, E.indicator (fun q => exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) *
        (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ))) q ∂(M.pmeasI ν) := by
  have hg : 1 - M.γ < 0 := by linarith
  have hpw := M.measurable_pw_joint hc.meas
  have hmr : Measurable fun q : ℝ × (IState × Path) => M.mr q.1 :=
    M.measurable_mr.comp measurable_fst
  obtain ⟨Vf, hVf⟩ : ∃ Vf : ℝ × (IState × Path) → ℝ, Vf = fun q =>
      exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ)) :=
    ⟨_, rfl⟩
  have hVfm : Measurable Vf := by
    rw [hVf]; exact (measurable_fst.const_mul M.ρ).neg.exp.mul ((hmr.pow_const _).mul
      ((hpw.sub measurable_const).pow_const _))
  have hVb : ∀ q ∈ E, |Vf q| ≤ M.mmin ^ (-M.γ) * η ^ (1 - M.γ) := by
    intro q hq
    have hτ := hE.dates q hq
    have hm := mr_pos htail hτ
    have hb := (hE.wealth q hq).1
    have hB : 0 < M.pw c q.1 q.2 - M.abar := lt_of_lt_of_le hE.pos hb
    have h1 : M.mr q.1 ^ (-M.γ) ≤ M.mmin ^ (-M.γ) :=
      Real.rpow_le_rpow_of_nonpos M.mmin_pos (M.mr_ge htail hτ) (by linarith [M.hγ])
    have h2 : (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ) ≤ η ^ (1 - M.γ) :=
      Real.rpow_le_rpow_of_nonpos hE.pos hb hg.le
    have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
    rw [hVf, abs_of_nonneg (by positivity)]
    calc exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ))
        ≤ 1 * (M.mmin ^ (-M.γ) * η ^ (1 - M.γ)) :=
          mul_le_mul hc1 (mul_le_mul h1 h2 (Real.rpow_nonneg hB.le _)
            (Real.rpow_nonneg M.mmin_pos.le _)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hVi : Integrable (E.indicator Vf) (M.pmeasI ν) := integrable_ind_bdd hE hVfm hVb
  have hV0 : ∀ q, 0 ≤ E.indicator Vf q := fun q => indicator_nonneg (fun q hq => by
    have hB : 0 < M.pw c q.1 q.2 - M.abar := lt_of_lt_of_le hE.pos (hE.wealth q hq).1
    rw [hVf]; exact mul_nonneg (exp_pos _).le (mul_nonneg (Real.rpow_nonneg (mr_nonneg _) _)
      (Real.rpow_nonneg hB.le _))) q
  have hT0 : ∀ q, 0 ≤ E.indicator (M.tailC c) q := fun q => indicator_nonneg (fun q _ =>
    setIntegral_nonneg measurableSet_Ioi fun s _ => mul_nonneg (exp_pos _).le
      (Real.rpow_nonneg (hc.nonneg _ _) _)) q
  have hTm : Measurable (E.indicator (M.tailC c)) := (measurable_tailC hc).indicator hE.meas
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hT0) hTm.aestronglyMeasurable]
  have hle : ∫⁻ q, ENNReal.ofReal (E.indicator (M.tailC c) q) ∂(M.pmeasI ν) ≤
      ∫⁻ q, ENNReal.ofReal (E.indicator Vf q) ∂(M.pmeasI ν) := by
    rw [pmeasI, lintegral_prod _ hTm.ennreal_ofReal.aemeasurable,
      lintegral_prod _ (hVfm.indicator hE.meas).ennreal_ofReal.aemeasurable]
    refine lintegral_mono fun τ => ?_
    by_cases hτ : τ ∈ Icc 0 M.T
    · obtain ⟨hTi, hineq⟩ := tail_switch_date htail hγ hsupp hE hc hf hJb hopt hτ
      have hVτi : Integrable (fun p => E.indicator Vf (τ, p)) (M.popP ν) := by
        have hτp : Measurable fun p : IState × Path => ((τ, p) : ℝ × (IState × Path)) :=
          measurable_const.prodMk measurable_id
        refine Integrable.of_bound ((hVfm.indicator hE.meas).comp hτp).aestronglyMeasurable
          (M.mmin ^ (-M.γ) * η ^ (1 - M.γ)) (ae_of_all _ fun p => ?_)
        show ‖E.indicator Vf (τ, p)‖ ≤ M.mmin ^ (-M.γ) * η ^ (1 - M.γ)
        by_cases hq : (τ, p) ∈ E
        · rw [indicator_of_mem hq, Real.norm_eq_abs]; exact hVb _ hq
        · rw [indicator_of_notMem hq, norm_zero]
          exact mul_nonneg (Real.rpow_nonneg M.mmin_pos.le _) (Real.rpow_nonneg hE.pos.le _)
      rw [← ofReal_integral_eq_lintegral_ofReal hTi (ae_of_all _ fun p => hT0 _),
        ← ofReal_integral_eq_lintegral_ofReal hVτi (ae_of_all _ fun p => hV0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hVf]; exact hineq
    · have h0 : ∀ p, (τ, p) ∉ E := fun p hq => hτ (hE.dates _ hq)
      simp only [indicator_of_notMem (h0 _), ENNReal.ofReal_zero, lintegral_zero, le_refl]
  rw [← ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ hV0)] at hle
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (integral_nonneg hV0), hVf] at h2

/-! ## Lemma 20, the lower bound (15) -/

/-- The scaling argument with `γ > 1`: `c ≥ m_r (a - a̲)`. -/
theorem lemma20_lower_gt (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hγ : 1 < M.γ) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → M.mr q.1 * (M.pw c q.1 q.2 - M.abar) ≤ c q.1 q.2 := by
  have hg : 1 - M.γ < 0 := by linarith
  have hpw := M.measurable_pw_joint hc.meas
  have hmr : Measurable fun q : ℝ × (IState × Path) => M.mr q.1 :=
    M.measurable_mr.comp measurable_fst
  have h := lower_ae (β := M.abar) (L := fun q => M.mr q.1 * (M.pw c q.1 q.2 - M.abar))
    htail hc hf (hmr.mul (hpw.sub measurable_const))
    (fun τ hτ x ω ω' hn hn' hs => by simp only [M.pw_adapted hc hτ x hn hn' hs]) (by
      intro η K2 E hE hEbad
      refine null_of_tail htail hsupp hE hc hf hJb hopt
        (fun s j => (M.dispInc_pos j (M.hr_hi s)).le) le_rfl
        (Bd := fun q => M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ))
        ((hmr.pow_const _).mul ((hpw.sub measurable_const).pow_const _))
        (fun q hq => mul_nonneg (Real.rpow_nonneg (mr_nonneg _) _)
          (Real.rpow_nonneg (by linarith [(hE.wealth q hq).1, hE.pos]) _)) ?_
        (tail_switch htail hγ hsupp hE hc hf hJb hopt) ?_
      · refine integrable_ind_bdd hE ((measurable_fst.const_mul M.ρ).neg.exp.mul
          ((hmr.pow_const _).mul ((hpw.sub measurable_const).pow_const _)))
          (B := M.mmin ^ (-M.γ) * η ^ (1 - M.γ)) (fun q hq => ?_)
        have hτ := hE.dates q hq
        have hb := (hE.wealth q hq).1
        have hB : 0 < M.pw c q.1 q.2 - M.abar := lt_of_lt_of_le hE.pos hb
        have h1 : M.mr q.1 ^ (-M.γ) ≤ M.mmin ^ (-M.γ) :=
          Real.rpow_le_rpow_of_nonpos M.mmin_pos (M.mr_ge htail hτ) (by linarith [M.hγ])
        have h2 : (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ) ≤ η ^ (1 - M.γ) :=
          Real.rpow_le_rpow_of_nonpos hE.pos hb hg.le
        have hc1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hτ.1])
        rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (Real.rpow_nonneg (mr_nonneg _) _)
          (Real.rpow_nonneg hB.le _)))]
        calc exp (-(M.ρ * q.1)) * (M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ))
            ≤ 1 * (M.mmin ^ (-M.γ) * η ^ (1 - M.γ)) :=
              mul_le_mul hc1 (mul_le_mul h1 h2 (Real.rpow_nonneg hB.le _)
                (Real.rpow_nonneg M.mmin_pos.le _)) (mul_nonneg (Real.rpow_nonneg (mr_nonneg _) _)
                  (Real.rpow_nonneg hB.le _)) zero_le_one
          _ = _ := one_mul _
      · intro q hq hcpos
        have hτ := hE.dates q hq
        have hm := mr_pos htail hτ
        have hB : 0 < M.pw c q.1 q.2 - M.abar := lt_of_lt_of_le hE.pos (hE.wealth q hq).1
        have hlt := hEbad q hq
        have h1 := Real.rpow_lt_rpow_of_neg hcpos hlt (by linarith [M.hγ] : -M.γ < 0)
        rw [Real.mul_rpow hm.le hB.le] at h1
        have e : (M.pw c q.1 q.2 - M.abar) * (M.mr q.1 ^ (-M.γ) *
            (M.pw c q.1 q.2 - M.abar) ^ (-M.γ)) =
            M.mr q.1 ^ (-M.γ) * (M.pw c q.1 q.2 - M.abar) ^ (1 - M.γ) := by
          rw [← rpow_neg_mul_self hB]; ring
        rw [← e]
        exact mul_lt_mul_of_pos_left h1 hB)
  filter_upwards [h] with q hq hτ
  by_cases hb : 0 < M.pw c q.1 q.2 - M.abar
  · exact hq hτ hb
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mr_nonneg _) (not_lt.mp hb)) (hc.nonneg _ _)

/-- **Lemma 20, the lower bound (15).** With `γ ≥ 1`, the optimal plan consumes at least the
propensity `m_r` times wealth above the limit: `c(t) ≥ m_r(t) (a(t) - a̲)` for almost every date
`t ∈ [0, T]` and almost every household. -/
theorem lemma20_lower (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hγ : 1 ≤ M.γ) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → M.mr q.1 * (M.pw c q.1 q.2 - M.abar) ≤ c q.1 q.2 := by
  rcases eq_or_lt_of_le hγ with h1 | h1
  · have h := lemma20_lower_log htail hsupp h1.symm hc hf hJb hopt
    filter_upwards [h] with q hq hτ
    have hm : M.mr q.1 = M.ρ := by
      unfold mr; rw [← h1]; exact PathBounds.mpc_log M.hρ hτ.2
    rw [hm]; exact hq hτ
  · exact lemma20_lower_gt htail hsupp h1 hc hf hJb hopt

end Model

end MFG.Household
