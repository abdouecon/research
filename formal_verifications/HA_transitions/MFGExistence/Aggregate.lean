import MFGExistence.Lemma20LowerGt

/-!
# Aggregation: Lemmas 7 and 20 for aggregate consumption, and Theorems 5 and 8

Taking expectations of the household bounds of Lemmas 7 and 20 gives the bounds on aggregate
consumption `C_r(t) = E c*(t)` in terms of aggregate wealth `M_r(t) = E a*(t)` and aggregate human
wealth `𝓗_r(t) = E H_{j(t),r}(t)`, which is `PathBounds.humanWealth` of the income paths of the
households (the Markov property at `t`). These are exactly the hypotheses `lemma20` and `lemmas` of
`theorem5_maps_band`, `theorem8_maps_band`, `corollary6_maps_band` and `corollary9_maps_band`
(`MFGExistence/PathBounds.lean`), which this file discharges for the model.

Here `c` is the optimal plan of the problem on `[0, ∞)`; by `optr_of_optI` and `lemma19_ii`
(`MFGExistence/LinkT.lean`) it is the optimal plan of `J_r` on `[0, T]`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable {M : Model}
variable {c : ℝ → IState × Path → ℝ}

/-- Aggregate wealth `M_r(t) = E a(t)`. -/
noncomputable def aggW (M : Model) (ν : Measure IState) (c : ℝ → IState × Path → ℝ) (t : ℝ) : ℝ :=
  ∫ p, M.pw c t p ∂(M.popP ν)

/-- Aggregate consumption `C_r(t) = E c(t)`. -/
noncomputable def aggC (M : Model) (ν : Measure IState) (c : ℝ → IState × Path → ℝ) (t : ℝ) : ℝ :=
  ∫ p, c t p ∂(M.popP ν)

/-- The income path of household `p`. -/
noncomputable def yPath (M : Model) (p : IState × Path) (s : ℝ) : ℝ := M.y (state p.1.2 s p.2)

lemma pvInc_eq_pvIncome (M : Model) (t : ℝ) (p : IState × Path) :
    M.pvInc t p = PathBounds.pvIncome M.r (M.yPath p) t := by
  unfold pvInc PathBounds.pvIncome PathBounds.cumRet yPath
  refine setIntegral_congr_fun measurableSet_Ioi (fun s _ => ?_)
  rw [M.R_sub s t]

/-- **Aggregate human wealth** is the expectation of `H_{j(t),r}(t)`. -/
lemma humanWealth_eq (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {t : ℝ}
    (ht : t ∈ Icc 0 M.T) :
    PathBounds.humanWealth (M.popP ν) M.r M.yPath t =
      ∫ p, M.Hum (state p.1.2 t p.2) t ∂(M.popP ν) := by
  unfold PathBounds.humanWealth
  have h := markov_pvInc htail ht (ν := ν) (G := fun _ => 1) measurable_const (C := 1)
    (fun _ => by simp) (fun _ _ _ _ _ _ => rfl)
  simp only [one_mul] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun p => (M.pvInc_eq_pvIncome t p).symm)

lemma mpc_eq_mr (M : Model) (t : ℝ) :
    PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t = M.mr t := rfl

/-- Wealth on `[0, T]` lies in `[a̲, Ā]` almost everywhere. -/
lemma ae_wealth_bounds {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → M.abar ≤ M.pw c q.1 q.2 ∧
      M.pw c q.1 q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := by
  have hpw := M.measurable_pw_joint hc.meas
  have hm : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ Icc 0 M.T → M.abar ≤ M.pw c q.1 q.2 ∧
      M.pw c q.1 q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)} := by
    have e : {q : ℝ × (IState × Path) | q.1 ∈ Icc 0 M.T → M.abar ≤ M.pw c q.1 q.2 ∧
        M.pw c q.1 q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)} =
        {q | q.1 ∈ Icc 0 M.T}ᶜ ∪ ({q | M.abar ≤ M.pw c q.1 q.2} ∩
          {q | M.pw c q.1 q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)}) := by
      ext q
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
      constructor
      · intro h
        by_cases h0 : q.1 ∈ Icc 0 M.T
        · exact Or.inr (h h0)
        · exact Or.inl h0
      · rintro (h | h) h0
        · exact absurd h0 h
        · exact h
    rw [e]
    exact (measurable_fst measurableSet_Icc).compl.union
      ((measurableSet_le measurable_const hpw).inter (measurableSet_le hpw measurable_const))
  rw [pmeasI, Measure.ae_prod_iff_ae_ae hm]
  refine ae_of_all _ fun σ => ?_
  filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA hσ
  refine ⟨(hp σ hσ.1).2, ?_⟩
  have := (M.lemma19_i_path (A0 := max A0 0) (le_max_right _ _) (le_trans hA.2 (le_max_left _ _))
    (j := p.1.2) (c := sec c p.1) (ω := p.2) (fun s => hc.nonneg s _) (hp M.T M.hT.le).1).1 σ hσ
  exact this

/-- From almost every date and household to almost every date: the bounds hold for almost every
household at almost every date of `[0, T]`. -/
lemma ae_dates_of_ae {ν : Measure IState} [IsProbabilityMeasure ν]
    {P : ℝ × (IState × Path) → Prop} (h : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → P q) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)), t ∈ Icc 0 M.T ∧ ∀ᵐ p ∂(M.popP ν), P (t, p) := by
  have h2 := Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ici (0:ℝ))) (ν := M.popP ν) h
  have hsub : Icc (0:ℝ) M.T ⊆ Ici 0 := fun t ht => mem_Ici.mpr ht.1
  have h3 := ae_mono (Measure.restrict_mono hsub le_rfl) h2
  filter_upwards [h3, ae_restrict_mem measurableSet_Icc] with t ht ht'
  exact ⟨ht', ht.mono fun p hp => hp ht'⟩

/-! ## Lemma 20 for aggregate consumption -/

/-- **Lemma 20, aggregate bounds** (`γ ≥ 1`): for almost every `t ∈ [0, T]`,
`m_r(t) (M_r(t) + |a̲|) ≤ C_r(t) ≤ m_r(t) (M_r(t) + 𝓗_r(t))`. This is the hypothesis `lemma20` of
`theorem5_maps_band`. -/
theorem lemma20_aggregate (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : 1 ≤ M.γ) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)),
      PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t * (M.aggW ν c t + -M.abar) ≤
          M.aggC ν c t ∧
        M.aggC ν c t ≤ PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t *
          (M.aggW ν c t + PathBounds.humanWealth (M.popP ν) M.r M.yPath t) := by
  have hU := lemma20_upper htail hsupp hc hf hJb hopt
  have hL := lemma20_lower htail hsupp hγ hc hf hJb hopt
  have hW := ae_wealth_bounds hsupp hc hf
  have hall : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      (M.mr q.1 * (M.pw c q.1 q.2 - M.abar) ≤ c q.1 q.2 ∧
        c q.1 q.2 ≤ M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1)) ∧
      (M.abar ≤ M.pw c q.1 q.2 ∧
        M.pw c q.1 q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)) := by
    filter_upwards [hU, hL, hW] with q h1 h2 h3 hq using ⟨⟨h2 hq, h1 hq⟩, h3 hq⟩
  filter_upwards [ae_dates_of_ae hall] with t ⟨ht, hp⟩
  rw [mpc_eq_mr, humanWealth_eq htail ht]
  have hm := mr_pos htail ht
  have hpwm : Measurable fun p => M.pw c t p := by
    have := (M.measurable_pw_joint hc.meas).comp (measurable_const.prodMk measurable_id
      (f := fun _ : IState × Path => t))
    simpa only [Function.comp_def, id] using this
  have hHm : Measurable fun p : IState × Path => M.Hum (state p.1.2 t p.2) t :=
    measurable_bool_dep (f := fun b (_ : IState × Path) => M.Hum b t) (measurable_state_pop t)
      (fun _ => measurable_const)
  have hcm : Measurable fun p => c t p := hc.meas.comp (measurable_const.prodMk measurable_id)
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := ⟨_, rfl⟩
  have hpwi : Integrable (fun p => M.pw c t p) (M.popP ν) := by
    refine Integrable.of_bound hpwm.aestronglyMeasurable (|M.abar| + |Wm|) ?_
    filter_upwards [hp] with p hp'
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨-, h1, h2⟩ := hp'
    constructor <;> [skip; skip] <;> nlinarith [neg_abs_le M.abar, le_abs_self Wm, abs_nonneg Wm,
      abs_nonneg M.abar, hWm ▸ h2]
  have hHi : Integrable (fun p : IState × Path => M.Hum (state p.1.2 t p.2) t) (M.popP ν) :=
    Integrable.of_bound hHm.aestronglyMeasurable (M.y true * M.pvUnitM t) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.Hum_nonneg _ _)]; exact Hum_le htail ht _)
  have hUi : Integrable (fun p => M.mr t * (M.pw c t p + M.Hum (state p.1.2 t p.2) t))
      (M.popP ν) := (hpwi.add hHi).const_mul _
  have hci : Integrable (fun p => c t p) (M.popP ν) := by
    refine hUi.mono' hcm.aestronglyMeasurable ?_
    filter_upwards [hp] with p hp'
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _)]
    exact hp'.1.2
  have hLi : Integrable (fun p => M.mr t * (M.pw c t p - M.abar)) (M.popP ν) :=
    (hpwi.sub (integrable_const _)).const_mul _
  constructor
  · calc M.mr t * (M.aggW ν c t + -M.abar) = ∫ p, M.mr t * (M.pw c t p - M.abar) ∂(M.popP ν) := by
          rw [integral_const_mul, integral_sub hpwi (integrable_const _), integral_const,
            probReal_univ, one_smul]; unfold aggW; ring
      _ ≤ M.aggC ν c t := integral_mono_ae hLi hci (hp.mono fun p hp' => hp'.1.1)
  · calc M.aggC ν c t ≤ ∫ p, M.mr t * (M.pw c t p + M.Hum (state p.1.2 t p.2) t) ∂(M.popP ν) :=
          integral_mono_ae hci hUi (hp.mono fun p hp' => hp'.1.2)
      _ = M.mr t * (M.aggW ν c t + ∫ p, M.Hum (state p.1.2 t p.2) t ∂(M.popP ν)) := by
          rw [integral_const_mul, integral_add hpwi hHi]; rfl

/-- **Lemmas 7 and 20, aggregate bounds** (`γ ≤ 1`, `p = (1-γ)/γ`): for almost every
`t ∈ [0, T]`, `m_r(t) (M_r(t) + |a̲| - p (𝓗_r(t) - |a̲|)) ≤ C_r(t) ≤ m_r(t) (M_r(t) + 𝓗_r(t))`.
This is the hypothesis `lemmas` of `theorem8_maps_band`. -/
theorem lemma7_aggregate (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ ≤ 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)),
      PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t * (M.aggW ν c t + -M.abar -
          (1 - M.γ) / M.γ * (PathBounds.humanWealth (M.popP ν) M.r M.yPath t - -M.abar)) ≤
          M.aggC ν c t ∧
        M.aggC ν c t ≤ PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t *
          (M.aggW ν c t + PathBounds.humanWealth (M.popP ν) M.r M.yPath t) := by
  have hU := lemma20_upper htail hsupp hc hf hJb hopt
  have hL : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      M.mr q.1 * ((M.pw c q.1 q.2 - M.abar) - (1 - M.γ) / M.γ *
        (M.Hum (state q.2.1.2 q.1 q.2.2) q.1 - -M.abar)) ≤ c q.1 q.2 := by
    rcases eq_or_lt_of_le hγ with h1 | h1
    · have h := lemma20_lower htail hsupp h1.ge hc hf hJb hopt
      filter_upwards [h] with q hq hτ
      rw [h1, sub_self, zero_div, zero_mul, sub_zero]; exact hq hτ
    · have h := lemma7 htail hsupp h1 hc hf hJb hopt
      filter_upwards [h] with q hq hτ using (hq hτ).2
  have hW := ae_wealth_bounds hsupp hc hf
  have hall : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      (M.mr q.1 * ((M.pw c q.1 q.2 - M.abar) - (1 - M.γ) / M.γ *
          (M.Hum (state q.2.1.2 q.1 q.2.2) q.1 - -M.abar)) ≤ c q.1 q.2 ∧
        c q.1 q.2 ≤ M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1)) ∧
      (M.abar ≤ M.pw c q.1 q.2 ∧
        M.pw c q.1 q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)) := by
    filter_upwards [hU, hL, hW] with q h1 h2 h3 hq using ⟨⟨h2 hq, h1 hq⟩, h3 hq⟩
  filter_upwards [ae_dates_of_ae hall] with t ⟨ht, hp⟩
  rw [mpc_eq_mr, humanWealth_eq htail ht]
  have hpwm : Measurable fun p => M.pw c t p := by
    have := (M.measurable_pw_joint hc.meas).comp (measurable_const.prodMk measurable_id
      (f := fun _ : IState × Path => t))
    simpa only [Function.comp_def, id] using this
  have hHm : Measurable fun p : IState × Path => M.Hum (state p.1.2 t p.2) t :=
    measurable_bool_dep (f := fun b (_ : IState × Path) => M.Hum b t) (measurable_state_pop t)
      (fun _ => measurable_const)
  have hcm : Measurable fun p => c t p := hc.meas.comp (measurable_const.prodMk measurable_id)
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := ⟨_, rfl⟩
  have hpwi : Integrable (fun p => M.pw c t p) (M.popP ν) := by
    refine Integrable.of_bound hpwm.aestronglyMeasurable (|M.abar| + |Wm|) ?_
    filter_upwards [hp] with p hp'
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨-, h1, h2⟩ := hp'
    constructor <;> [skip; skip] <;> nlinarith [neg_abs_le M.abar, le_abs_self Wm, abs_nonneg Wm,
      abs_nonneg M.abar, hWm ▸ h2]
  have hHi : Integrable (fun p : IState × Path => M.Hum (state p.1.2 t p.2) t) (M.popP ν) :=
    Integrable.of_bound hHm.aestronglyMeasurable (M.y true * M.pvUnitM t) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.Hum_nonneg _ _)]; exact Hum_le htail ht _)
  have hUi : Integrable (fun p => M.mr t * (M.pw c t p + M.Hum (state p.1.2 t p.2) t))
      (M.popP ν) := (hpwi.add hHi).const_mul _
  have hci : Integrable (fun p => c t p) (M.popP ν) := by
    refine hUi.mono' hcm.aestronglyMeasurable ?_
    filter_upwards [hp] with p hp'
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _)]
    exact hp'.1.2
  have hLi : Integrable (fun p => M.mr t * ((M.pw c t p - M.abar) - (1 - M.γ) / M.γ *
      (M.Hum (state p.1.2 t p.2) t - -M.abar))) (M.popP ν) :=
    ((hpwi.sub (integrable_const _)).sub ((hHi.sub (integrable_const _)).const_mul _)).const_mul _
  constructor
  · calc M.mr t * (M.aggW ν c t + -M.abar - (1 - M.γ) / M.γ *
          (∫ p, M.Hum (state p.1.2 t p.2) t ∂(M.popP ν) - -M.abar)) =
        ∫ p, M.mr t * ((M.pw c t p - M.abar) - (1 - M.γ) / M.γ *
          (M.Hum (state p.1.2 t p.2) t - -M.abar)) ∂(M.popP ν) := by
          have hA : Integrable (fun p => M.pw c t p - M.abar) (M.popP ν) :=
            hpwi.sub (integrable_const _)
          have hHa : Integrable (fun p => M.Hum (state p.1.2 t p.2) t - -M.abar) (M.popP ν) :=
            hHi.sub (integrable_const _)
          have hBi : Integrable (fun p => (1 - M.γ) / M.γ *
              (M.Hum (state p.1.2 t p.2) t - -M.abar)) (M.popP ν) := hHa.const_mul _
          rw [integral_const_mul, integral_sub hA hBi, integral_const_mul,
            integral_sub hpwi (integrable_const _), integral_sub hHi (integrable_const _),
            integral_const, integral_const, probReal_univ, one_smul]
          unfold aggW; ring
      _ ≤ M.aggC ν c t := integral_mono_ae hLi hci (hp.mono fun p hp' => hp'.1.1)
  · calc M.aggC ν c t ≤ ∫ p, M.mr t * (M.pw c t p + M.Hum (state p.1.2 t p.2) t) ∂(M.popP ν) :=
          integral_mono_ae hci hUi (hp.mono fun p hp' => hp'.1.2)
      _ = M.mr t * (M.aggW ν c t + ∫ p, M.Hum (state p.1.2 t p.2) t ∂(M.popP ν)) := by
          rw [integral_const_mul, integral_add hpwi hHi]; rfl

/-! ## Theorems 5 and 8 and Corollaries 6 and 9 for the model -/

lemma measurable_yPath (M : Model) (p : IState × Path) : Measurable (M.yPath p) :=
  M.measurable_y_state p.1.2 p.2

lemma yPath_bounds (M : Model) (p : IState × Path) (s : ℝ) :
    0 ≤ M.yPath p s ∧ M.yPath p s ≤ M.y true := ⟨M.y_nonneg _, M.y_le _⟩

/-- **Theorem 5 for the model** (`γ ≥ 1`): with the bounds of Lemma 20 proved for the optimal
plan, `Φ(r)(t) ∈ [r̲, r̄]` for almost every `t ∈ [0, T]` under conditions (5) and (6). The
hypothesis `lemma20` of `theorem5_maps_band` is `lemma20_aggregate`. -/
theorem theorem5_maps_band_model (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : 1 ≤ M.γ) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {B mlo mhi Hbar Ymin Ymax : ℝ}
    {Y : ℝ → ℝ} (hB : 0 < B) (hY : ∀ t ∈ Icc 0 M.T, Ymin ≤ Y t ∧ Y t ≤ Ymax)
    (hmlo : ∀ t ∈ Icc 0 M.T,
      mlo ≤ PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rlo M.rinf M.T t)
    (hmhi : ∀ t ∈ Icc 0 M.T,
      PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rhi M.rinf M.T t ≤ mhi)
    (hHbar : ∀ t ∈ Icc 0 M.T, M.y true * PathBounds.Pint M.rlo M.rinf (M.T - t) ≤ Hbar)
    (condL : mlo * (B + -M.abar) - Ymax ≥ M.rlo * B)
    (condU : mhi * (B + Hbar) - Ymin ≤ M.rhi * B) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)),
      M.rlo ≤ phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) (Y t) ∧
        phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) (Y t) ≤ M.rhi :=
  theorem5_maps_band hγ M.hrinf M.hrinfρ (inBand htail) M.measurable_yPath
    (fun p s _ => M.yPath_bounds p s) hB (by linarith [M.habar]) hY
    (lemma20_aggregate htail hsupp hγ hc hf hJb hopt) hmlo hmhi hHbar condL condU

/-- **Theorem 8 for the model** (`γ ≤ 1`): with the bounds of Lemmas 7 and 20 proved for the
optimal plan, `Φ(r)(t) ∈ [r̲, r̄]` for almost every `t ∈ [0, T]` under conditions (8) and (9).
The hypothesis `lemmas` of `theorem8_maps_band` is `lemma7_aggregate`. -/
theorem theorem8_maps_band_model (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ ≤ 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {B mlo' Hbar Ymax : ℝ} {Y : ℝ → ℝ}
    (hB : 0 < B) (hY : ∀ t ∈ Icc 0 M.T, Y t ≤ Ymax)
    (hmlo : ∀ t ∈ Icc 0 M.T,
      mlo' ≤ PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rhi M.rinf M.T t)
    (hHbar : ∀ t ∈ Icc 0 M.T, M.y true * PathBounds.Pint M.rlo M.rinf (M.T - t) ≤ Hbar)
    (sign : B + (1 + (1 - M.γ) / M.γ) * -M.abar - (1 - M.γ) / M.γ * Hbar ≥ 0)
    (condL : mlo' * (B + (1 + (1 - M.γ) / M.γ) * -M.abar - (1 - M.γ) / M.γ * Hbar) - Ymax ≥
      M.rlo * B)
    (condU : ∀ t ∈ Icc 0 M.T,
      PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rlo M.rinf M.T t *
        (B + M.y true * PathBounds.Pint M.rlo M.rinf (M.T - t)) - Y t ≤ M.rhi * B) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)),
      M.rlo ≤ phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) (Y t) ∧
        phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) (Y t) ≤ M.rhi :=
  theorem8_maps_band M.hγ hγ rfl M.hrinf M.hrinfρ (inBand htail) M.measurable_yPath
    (fun p s _ => M.yPath_bounds p s) hB hY
    (lemma7_aggregate htail hsupp hγ hc hf hJb hopt) hmlo hHbar sign condL condU

/-- **Corollary 6 for the model** (logarithmic utility, constant aggregate income `Y`): if the
band is `[r̲_B, r̄_B]` and `r∞` is a stationary equilibrium rate, `Φ(r)(t) ∈ [r̲_B, r̄_B]` for almost
every `t ∈ [0, T]`. The hypothesis `lemma20` of `corollary6_maps_band` is `lemma20_aggregate`. -/
theorem corollary6_maps_band_model (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ = 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {B Y : ℝ} (hB : 0 < B) (hY0 : 0 < Y)
    (hY : Y ≤ M.y true) (stationary_lemma20 : Y + M.rinf * B ≥ M.ρ * (B + -M.abar))
    (hlo_def : M.rlo = M.ρ - (Y - M.ρ * -M.abar) / B)
    (hhi_def : M.rhi = M.ρ + (M.ρ * M.y true / M.rlo - Y) / B) (hlo : 0 < M.rlo) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)),
      M.rlo ≤ phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ 1) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) Y ∧
        phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ 1) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) Y ≤ M.rhi := by
  have h := lemma20_aggregate htail hsupp hγ.ge hc hf hJb hopt
  rw [hγ] at h
  exact corollary6_maps_band M.hρ hB hY0 hY M.hrinf M.hrinfρ (by linarith [M.habar])
    stationary_lemma20 hlo_def hhi_def hlo (inBand htail) M.measurable_yPath
    (fun p s _ => M.yPath_bounds p s) h

/-- **Corollary 9 for the model** (`γ ≤ 1`, constant aggregate income `Y`): under conditions (10)
and (11), `Φ(r)(t) ∈ [r̲, r̄]` for almost every `t ∈ [0, T]`. The hypothesis `lemmas` of
`corollary9_maps_band` is `lemma7_aggregate`. -/
theorem corollary9_maps_band_model (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) (hγ : M.γ ≤ 1) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {B Y : ℝ} (hlo : 0 < M.rlo)
    (hthhi : 0 < theta M.ρ ((1 - M.γ) / M.γ) M.rhi) (hB : 0 < B) (hY : 0 ≤ Y)
    (condLstar : theta M.ρ ((1 - M.γ) / M.γ) M.rhi * (B + (1 + (1 - M.γ) / M.γ) * -M.abar -
      (1 - M.γ) / M.γ * M.y true / M.rlo) - Y ≥ M.rlo * B)
    (condUstar : theta M.ρ ((1 - M.γ) / M.γ) M.rlo * (B + M.y true / M.rlo) - Y ≤ M.rhi * B) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)),
      M.rlo ≤ phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) Y ∧
        phiAt B (PathBounds.mpc (PathBounds.thetaCRRA M.ρ M.γ) M.r t) (M.aggW ν c t)
          (M.aggC ν c t) Y ≤ M.rhi :=
  corollary9_maps_band M.hγ hγ rfl M.hrinf M.hrinfρ hlo M.hlo M.hhi hthhi (inBand htail)
    M.measurable_yPath (fun p s _ => M.yPath_bounds p s) hB hY (M.y_nonneg true)
    (lemma7_aggregate htail hsupp hγ hc hf hJb hopt) condLstar condUstar

end Model

end MFG.Household
