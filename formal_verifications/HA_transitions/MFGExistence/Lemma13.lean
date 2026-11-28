import MFGExistence.Lemma13Path

/-!
# Lemma 13: aggregate consumption has a continuous version (Step 4)

Let `c` be the clamped optimal plan. For every household `p`, `l13_cver t p` is the upper limit of
the averages of consumption over the windows `[t - h, t + h] ∩ [0, T]`, `h = 1/(n+1)`. It is a
jointly measurable function.

* Along a good path, at a date `t₀ ∈ [0, T]` at which income does not switch, consumption has an
  essential limit (`l13_essLim`), so `l13_cver · p` is continuous within `[0, T]` at `t₀`
  (`l13_cver_continuousWithinAt`).
* By Lebesgue's differentiation theorem, `l13_cver t p = c t p` at almost every date (`l13_cver_ae_eq`).

Income does not switch at a given date with probability one, so aggregate consumption of the
version, `t ↦ E l13_cver t`, is continuous on `[0, T]` by dominated convergence, and it agrees with
aggregate consumption at almost every date of `[0, T]` (`l13_aggC_continuous`). This is Step 4 of
the proof of Lemma 13: with `a̲ = 0`, aggregate consumption has a continuous version.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable {M : Model} {ν : Measure IState} {c : ℝ → IState × Path → ℝ} {K : ℝ}

/-! ## Window averages -/

/-- The lower end of the window `[t - h, t + h] ∩ [0, T]`. -/
noncomputable def l13_winLo (t h : ℝ) : ℝ := max (t - h) 0

variable (M) in
/-- The upper end of the window `[t - h, t + h] ∩ [0, T]`. -/
noncomputable def l13_winHi (t h : ℝ) : ℝ := min (t + h) M.T

variable (M) in
/-- The average of consumption over the window. -/
noncomputable def l13_avgC (c : ℝ → IState × Path → ℝ) (p : IState × Path) (t h : ℝ) : ℝ :=
  ((∫ s in (0:ℝ)..M.l13_winHi t h, c s p) - ∫ s in (0:ℝ)..l13_winLo t h, c s p) /
    (M.l13_winHi t h - l13_winLo t h)

variable (M) in
/-- **The version of consumption**: the upper limit of the window averages. -/
noncomputable def l13_cver (c : ℝ → IState × Path → ℝ) (t : ℝ) (p : IState × Path) : ℝ :=
  limsup (fun n : ℕ => M.l13_avgC c p t (1 / ((n:ℝ) + 1))) atTop

lemma l13_winLo_lt_winHi {t h : ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 < h) : l13_winLo t h < M.l13_winHi t h := by
  unfold l13_winLo l13_winHi
  exact max_lt (lt_min (by linarith) (by linarith [ht.2])) (lt_min (by linarith [ht.1]) M.hT)

lemma l13_avgC_eq {p : IState × Path} {t h : ℝ} (ht : t ∈ Icc 0 M.T) (hh : 0 < h)
    (hI : IntervalIntegrable (fun s => c s p) volume 0 M.T) :
    M.l13_avgC c p t h = (∫ s in l13_winLo t h..M.l13_winHi t h, c s p) / (M.l13_winHi t h - l13_winLo t h) := by
  unfold l13_avgC
  have h0 : 0 ≤ l13_winLo t h := le_max_right _ _
  have h1 : M.l13_winHi t h ≤ M.T := min_le_right _ _
  have hlh := l13_winLo_lt_winHi (M := M) ht hh
  have hsub : ∀ x, 0 ≤ x → x ≤ M.T → IntervalIntegrable (fun s => c s p) volume 0 x := fun x hx0 hxT =>
    hI.mono_set (by rw [uIcc_of_le hx0, uIcc_of_le M.hT.le]; exact Icc_subset_Icc le_rfl hxT)
  rw [intervalIntegral.integral_interval_sub_left (hsub _ (by linarith) h1)
    (hsub _ h0 (by linarith))]

/-- Averages of a function with values in `[lo, hi]` on `[0, T]` lie in `[lo, hi]`. -/
lemma l13_avgC_mem (hO : M.L13OptB ν c K) {p : IState × Path} {t h : ℝ} (ht : t ∈ Icc 0 M.T)
    (hh : 0 < h) (hI : IntervalIntegrable (fun s => c s p) volume 0 M.T) :
    M.l13_clow ≤ M.l13_avgC c p t h ∧ M.l13_avgC c p t h ≤ K := by
  rw [l13_avgC_eq ht hh hI]
  have hlh := l13_winLo_lt_winHi (M := M) ht hh
  have h0 : 0 ≤ l13_winLo t h := le_max_right _ _
  have h1 : M.l13_winHi t h ≤ M.T := min_le_right _ _
  have hI' : IntervalIntegrable (fun s => c s p) volume (l13_winLo t h) (M.l13_winHi t h) :=
    hI.mono_set (by rw [uIcc_of_le hlh.le, uIcc_of_le M.hT.le]; exact Icc_subset_Icc h0 h1)
  have hd : 0 < M.l13_winHi t h - l13_winLo t h := by linarith
  have hmem : ∀ s ∈ Icc (l13_winLo t h) (M.l13_winHi t h), s ∈ Icc 0 M.T := fun s hs =>
    ⟨le_trans h0 hs.1, le_trans hs.2 h1⟩
  have hlo := intervalIntegral.integral_mono_on hlh.le intervalIntegrable_const hI'
    (fun s hs => hO.lo s (hmem s hs) p)
  have hhi := intervalIntegral.integral_mono_on hlh.le hI' intervalIntegrable_const
    (fun s hs => hO.hi s (hmem s hs) p)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  constructor
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]; linarith

/-- Window averages near an essential limit are near it. -/
lemma l13_avgC_near {p : IState × Path} (hI : IntervalIntegrable (fun s => c s p) volume 0 M.T)
    {t0 L ε δ : ℝ} (hδ : 0 < δ)
    (hL : ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → |s - t0| < δ → |c s p - L| ≤ ε) {t h : ℝ}
    (ht : t ∈ Icc 0 M.T) (htd : |t - t0| < δ / 2) (hh : 0 < h) (hhd : h ≤ δ / 2) :
    |M.l13_avgC c p t h - L| ≤ ε := by
  rw [l13_avgC_eq ht hh hI]
  have hlh := l13_winLo_lt_winHi (M := M) ht hh
  have h0 : 0 ≤ l13_winLo t h := le_max_right _ _
  have h1 : M.l13_winHi t h ≤ M.T := min_le_right _ _
  have hd : 0 < M.l13_winHi t h - l13_winLo t h := by linarith
  have hI' : IntervalIntegrable (fun s => c s p) volume (l13_winLo t h) (M.l13_winHi t h) :=
    hI.mono_set (by rw [uIcc_of_le hlh.le, uIcc_of_le M.hT.le]; exact Icc_subset_Icc h0 h1)
  have hlo1 : t - h ≤ l13_winLo t h := le_max_left _ _
  have hhi1 : M.l13_winHi t h ≤ t + h := min_le_left _ _
  rw [abs_lt] at htd
  rw [abs_le]
  have hint : ∀ s ∈ Icc (l13_winLo t h) (M.l13_winHi t h), s ∈ Icc 0 M.T ∧ |s - t0| < δ := by
    intro s hs
    refine ⟨⟨le_trans h0 hs.1, le_trans hs.2 h1⟩, ?_⟩
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hae : ∀ᵐ s ∂(volume.restrict (Icc (l13_winLo t h) (M.l13_winHi t h))), |c s p - L| ≤ ε := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hL] with s hs hsI
    exact hs (hint s hsI).1 (hint s hsI).2
  have hlo := intervalIntegral.integral_mono_ae_restrict hlh.le intervalIntegrable_const hI' (by
    filter_upwards [hae] with s hs
    rw [abs_le] at hs; show L - ε ≤ c s p; linarith [hs.1])
  have hhi := intervalIntegral.integral_mono_ae_restrict hlh.le hI' intervalIntegrable_const (by
    filter_upwards [hae] with s hs
    rw [abs_le] at hs; show c s p ≤ L + ε; linarith [hs.2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hd]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hd]; linarith

/-- The upper limit of a sequence that eventually lies in `[a, b]`. -/
lemma l13_limsup_mem_of_eventually {u : ℕ → ℝ} {lo hi a b : ℝ} (hlo : ∀ n, lo ≤ u n)
    (hhi : ∀ n, u n ≤ hi) (ha : ∀ᶠ n in atTop, a ≤ u n) (hb : ∀ᶠ n in atTop, u n ≤ b) :
    a ≤ limsup u atTop ∧ limsup u atTop ≤ b := by
  have hB : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨hi, hhi⟩
  have hC : IsCoboundedUnder (· ≤ ·) atTop u :=
    (isBoundedUnder_of ⟨lo, hlo⟩ : IsBoundedUnder (· ≥ ·) atTop u).isCoboundedUnder_le
  refine ⟨le_limsup_of_le hB fun b' hb' => ?_, limsup_le_of_le hC hb⟩
  obtain ⟨n, h1, h2⟩ := (ha.and hb').exists
  linarith

/-! ## The version is continuous at dates without a switch -/

/-- **Along a good path, the version is continuous within `[0, T]` at every date at which
income does not switch.** -/
theorem l13_cver_continuousWithinAt (habar : M.abar = 0) (hO : M.L13OptB ν c K) {p : IState × Path}
    (hp : M.L13GoodPath c K p) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 M.T)
    (hns : ∃ δ > 0, ∀ s, |s - t0| < δ → njumps s p.2 = njumps t0 p.2) :
    ContinuousWithinAt (fun t => M.l13_cver c t p) (Icc 0 M.T) t0 := by
  obtain ⟨L, hL⟩ := l13_essLim habar hO hp ht0 hns
  have hI : IntervalIntegrable (fun s => c s p) volume 0 M.T := (hp.feas M.T M.hT.le).1
  -- near `t₀`, the version is near `L`
  have hnear : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Icc 0 M.T, |t - t0| < δ → |M.l13_cver c t p - L| ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδL⟩ := hL ε hε
    refine ⟨δ / 2, by linarith, fun t ht htd => ?_⟩
    have hev : ∀ᶠ n : ℕ in atTop, |M.l13_avgC c p t (1 / ((n:ℝ) + 1)) - L| ≤ ε := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
      filter_upwards [eventually_ge_atTop N] with n hn
      refine l13_avgC_near hI hδ hδL ht htd (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (2 / δ) < (n:ℝ) + 1 := by
        have : (N:ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ hδ] at this
      linarith
    have hm := l13_limsup_mem_of_eventually (u := fun n : ℕ => M.l13_avgC c p t (1 / ((n:ℝ) + 1)))
      (a := L - ε) (b := L + ε)
      (fun n => (l13_avgC_mem hO ht (by positivity) hI).1)
      (fun n => (l13_avgC_mem hO ht (by positivity) hI).2)
      (hev.mono fun n hn => by rw [abs_le] at hn; linarith [hn.1])
      (hev.mono fun n hn => by rw [abs_le] at hn; linarith [hn.2])
    unfold l13_cver
    rw [abs_le]; constructor <;> linarith [hm.1, hm.2]
  have h0 : M.l13_cver c t0 p = L := by
    refine eq_of_abs_sub_le_all fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hnear ε hε
    exact h t0 ht0 (by simp [hδ])
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hnear (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun t ht htd => ?_⟩
  rw [Real.dist_eq] at htd ⊢
  rw [h0]
  exact lt_of_le_of_lt (h t ht htd) (by linarith)

/-! ## The version agrees with consumption almost everywhere -/

/-- **Lebesgue's differentiation theorem**: the version agrees with consumption at almost every
date of `(0, T)`. -/
theorem l13_cver_ae_eq (hO : M.L13OptB ν c K) {p : IState × Path}
    (hI : IntervalIntegrable (fun s => c s p) volume 0 M.T) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 M.T → M.l13_cver c t p = c t p := by
  filter_upwards [hI.ae_hasDerivAt_integral] with t ht htI
  have htI' : t ∈ uIcc 0 M.T := by rw [uIcc_of_le M.hT.le]; exact ⟨htI.1.le, htI.2.le⟩
  have hd := ht htI' 0 (by rw [uIcc_of_le M.hT.le]; exact ⟨le_rfl, M.hT.le⟩)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => ∫ s in (0:ℝ)..x, c s p := ⟨_, rfl⟩
  rw [← hF] at hd
  have hslope := hd.tendsto_slope
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  have hp1 : Tendsto (fun n : ℕ => t + 1 / ((n:ℝ) + 1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).add h0
    · simp only [mem_compl_iff, mem_singleton_iff]; linarith [hpos n]
  have hp2 : Tendsto (fun n : ℕ => t - 1 / ((n:ℝ) + 1)) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := t)).sub h0
    · simp only [mem_compl_iff, mem_singleton_iff]; linarith [hpos n]
  have hlim := ((hslope.comp hp1).add (hslope.comp hp2)).div_const 2
  rw [show (c t p + c t p) / 2 = c t p by ring] at hlim
  -- for large `n` the window is `[t - h, t + h]`
  have heq : ∀ᶠ n : ℕ in atTop, M.l13_avgC c p t (1 / ((n:ℝ) + 1)) =
      ((slope F t ∘ fun n : ℕ => t + 1 / ((n:ℝ) + 1)) n +
        (slope F t ∘ fun n : ℕ => t - 1 / ((n:ℝ) + 1)) n) / 2 := by
    have hm : 0 < min t (M.T - t) := lt_min htI.1 (by linarith [htI.2])
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / min t (M.T - t))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : 1 / ((n:ℝ) + 1) < min t (M.T - t) := by
      rw [div_lt_iff₀ (by positivity)]
      have : (N:ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_iff₀ hm] at hN
      nlinarith
    have hlo : l13_winLo t (1 / ((n:ℝ) + 1)) = t - 1 / ((n:ℝ) + 1) := by
      unfold l13_winLo; rw [max_eq_left]; linarith [min_le_left t (M.T - t)]
    have hhi : M.l13_winHi t (1 / ((n:ℝ) + 1)) = t + 1 / ((n:ℝ) + 1) := by
      unfold l13_winHi; rw [min_eq_left]; linarith [min_le_right t (M.T - t)]
    unfold l13_avgC
    rw [hlo, hhi]
    simp only [Function.comp, slope_def_field]
    rw [hF]
    have hne : (1 / ((n:ℝ) + 1)) ≠ 0 := (hpos n).ne'
    field_simp
    ring
  unfold l13_cver
  exact (hlim.congr' (heq.mono fun n hn => hn.symm)).limsup_eq

/-! ## Measurability -/

lemma l13_measurable_avgC (hO : M.L13OptB ν c K) (h : ℝ) :
    Measurable fun q : ℝ × (IState × Path) => M.l13_avgC c q.2 q.1 h := by
  have hF := measurable_intervalIntegral_param' (α := IState × Path) hO.plan.meas
  have h1 : Measurable fun q : ℝ × (IState × Path) => ∫ s in (0:ℝ)..M.l13_winHi q.1 h, c s q.2 := by
    have hw : Measurable fun q : ℝ × (IState × Path) => M.l13_winHi q.1 h :=
      ((measurable_fst.add_const h).min measurable_const)
    have := hF.comp (hw.prodMk measurable_snd)
    simpa only [Function.comp_def] using this
  have h2 : Measurable fun q : ℝ × (IState × Path) => ∫ s in (0:ℝ)..l13_winLo q.1 h, c s q.2 := by
    have hw : Measurable fun q : ℝ × (IState × Path) => l13_winLo q.1 h :=
      ((measurable_fst.sub_const h).max measurable_const)
    have := hF.comp (hw.prodMk measurable_snd)
    simpa only [Function.comp_def] using this
  have h3 : Measurable fun q : ℝ × (IState × Path) => M.l13_winHi q.1 h - l13_winLo q.1 h :=
    ((measurable_fst.add_const h).min measurable_const).sub
      ((measurable_fst.sub_const h).max measurable_const)
  exact (h1.sub h2).div h3

lemma l13_measurable_cver (hO : M.L13OptB ν c K) :
    Measurable fun q : ℝ × (IState × Path) => M.l13_cver c q.1 q.2 :=
  Measurable.limsup fun n => l13_measurable_avgC hO (1 / ((n:ℝ) + 1))

/-! ## Step 4: aggregation -/

/-- The version lies in `[c̲, K]` on `[0, T]` along a path with integrable consumption. -/
lemma l13_cver_mem (hO : M.L13OptB ν c K) {p : IState × Path}
    (hI : IntervalIntegrable (fun s => c s p) volume 0 M.T) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.l13_clow ≤ M.l13_cver c t p ∧ M.l13_cver c t p ≤ K :=
  l13_limsup_mem_of_eventually (fun n => (l13_avgC_mem hO ht (by positivity) hI).1)
    (fun n => (l13_avgC_mem hO ht (by positivity) hI).2)
    (Eventually.of_forall fun n => (l13_avgC_mem hO ht (by positivity) hI).1)
    (Eventually.of_forall fun n => (l13_avgC_mem hO ht (by positivity) hI).2)

set_option maxHeartbeats 2000000 in
-- the aggregation elaborates slowly
/-- **Lemma 13, aggregate consumption (Step 4).** With `a̲ = 0`, aggregate consumption of the
optimal plan has a continuous version on `[0, T]`: there is a function, continuous on `[0, T]`,
equal to `C_r(t) = E c*(t)` at almost every date of `[0, T]`. -/
theorem l13_aggC_continuous (habar : M.abar = 0) (htail : M.Tail) [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) {c0 : ℝ → IState × Path → ℝ} (hc : IsPPlan c0)
    (hf : M.PFeasI ν c0) (hJb : M.JI ν c0 ≠ ⊥) (hopt : M.JI ν c0 = M.VI ν) :
    ∃ C : ℝ → ℝ, ContinuousOn C (Icc 0 M.T) ∧
      ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → C t = M.aggC ν c0 t := by
  have hO := l13_clampC_optB htail hsupp hc hf hJb hopt
  obtain ⟨c, hcdef⟩ : ∃ c, c = M.l13_clampC A0 c0 := ⟨_, rfl⟩
  rw [← hcdef] at hO
  have hK := hO.K_pos.le
  have hmeas := l13_measurable_cver hO
  have hIp : ∀ᵐ p ∂(M.popP ν), IntervalIntegrable (fun s => c s p) volume 0 M.T :=
    hO.feas.mono fun p hp => (hp M.T M.hT.le).1
  refine ⟨fun t => ∫ p, M.l13_cver c t p ∂(M.popP ν), ?_, ?_⟩
  · -- continuity, by dominated convergence
    intro t0 ht0
    refine continuousWithinAt_of_dominated (bound := fun _ => M.l13_cmax A0) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun t => ?_
      have := hmeas.comp ((measurable_const (a := t)).prodMk
        (measurable_id : Measurable fun p : IState × Path => p))
      exact (show Measurable fun p : IState × Path => M.l13_cver c t p by
        simpa only [Function.comp_def, id] using this).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hIp] with p hp
      have hm := l13_cver_mem hO hp ht
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans l13_clow_pos.le hm.1)]
      rw [hcdef] at hm ⊢
      exact hm.2
    · filter_upwards [l13_ae_goodPath htail hO, l13_ae_no_switch_at (M := M) (ν := ν) t0,
        M.lk_ae_nice ν] with p hp hno hn
      refine l13_cver_continuousWithinAt habar hO hp ht0 ?_
      rcases eq_or_lt_of_le ht0.1 with h0 | h0
      · obtain ⟨δ, hδ, h⟩ := l13_no_switch_start hn
        refine ⟨δ, hδ, fun s hs => ?_⟩
        rw [← h0] at hs ⊢
        rw [h s (by rw [abs_lt] at hs; linarith [hs.2]), h 0 hδ]
      · exact l13_no_switch_near hn h0 hno
  · -- the version agrees with consumption almost everywhere
    have hP : MeasurableSet {q : ℝ × (IState × Path) |
        q.1 ∈ Ioo 0 M.T → M.l13_cver c q.1 q.2 = c q.1 q.2} := by
      have e : {q : ℝ × (IState × Path) | q.1 ∈ Ioo 0 M.T → M.l13_cver c q.1 q.2 = c q.1 q.2} =
          {q | q.1 ∈ Ioo 0 M.T}ᶜ ∪ {q | M.l13_cver c q.1 q.2 = c q.1 q.2} := by
        ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [e]
      exact (measurableSet_Ioo.preimage measurable_fst).compl.union
        (measurableSet_eq_fun hmeas hO.plan.meas)
    have h1 : ∀ᵐ p ∂(M.popP ν), ∀ᵐ t ∂(volume.restrict (Ici (0:ℝ))),
        t ∈ Ioo 0 M.T → M.l13_cver c t p = c t p := by
      filter_upwards [hIp] with p hp
      exact ae_restrict_of_ae (l13_cver_ae_eq hO hp)
    have h2 := (Measure.ae_ae_comm (μ := volume.restrict (Ici (0:ℝ))) (ν := M.popP ν)
      (p := fun t p => t ∈ Ioo 0 M.T → M.l13_cver c t p = c t p) hP).mpr h1
    have h3 : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Ioo 0 M.T → M.l13_cver c q.1 q.2 = c q.1 q.2 := by
      rw [pmeasI, Measure.ae_prod_iff_ae_ae hP]; exact h2
    have h4 : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Ioo 0 M.T → M.l13_cver c q.1 q.2 = c0 q.1 q.2 := by
      filter_upwards [h3, l13_clampC_ae_eq htail hsupp hc hf hJb hopt] with q hq hq' hqI
      rw [hq hqI, hcdef, hq']
    have h5 := Measure.ae_ae_of_ae_prod (show ∀ᵐ q ∂((volume.restrict (Ici (0:ℝ))).prod
      (M.popP ν)), q.1 ∈ Ioo 0 M.T → M.l13_cver c q.1 q.2 = c0 q.1 q.2 from h4)
    rw [ae_restrict_iff' measurableSet_Ici] at h5
    have hne0 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    have hneT : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ M.T :=
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
    filter_upwards [h5, hne0, hneT] with t ht ht0 htT htI
    have htI' : t ∈ Ioo 0 M.T := ⟨lt_of_le_of_ne htI.1 (Ne.symm ht0), lt_of_le_of_ne htI.2 htT⟩
    unfold aggC
    refine integral_congr_ae ?_
    filter_upwards [ht htI.1] with p hp using hp htI'


end Model

end MFG.Household
