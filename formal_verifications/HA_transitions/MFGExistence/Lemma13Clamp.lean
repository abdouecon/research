import MFGExistence.Lemma13Markov

/-!
# Lemma 13: a clamped optimal plan, and moving consumption across dates

By Step 1 (`l13_step1`) and the upper bound (14) of Lemma 20, optimal consumption lies in
`[c̲, c̄]` at almost every date of `[0, T]`, for almost every household. Clamping it to this
interval on `[0, T]` changes it only on a null set, so the clamped plan `l13_clampC` is optimal too
(`l13_clampC_opt`), and it satisfies the bounds at every date of `[0, T]` and for every household.
Steps 2 and 3 work with it.

Both steps move consumption from a date `t` to the date `t + d`: `l13_mvD A c w d s` is the
consumption at `s - d` of the households in `A`, carried to `s` at interest and weighted by
`w(s - d, s)`, the indicator of no income switch (Step 2) or one (Step 3). At prices of date
zero, it never exceeds the consumption that was moved (`l13_integral_mvD_le`), and integrals against
it are integrals at the earlier date (`l13_integral_mvD_shift`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Histories determine the jump dates -/

/-- Along paths of the canonical space, equal histories up to `s` have the same jump dates up
to `s`. -/
lemma l13_jt_eq_of_sameHist {s : ℝ} {ω ω' : Path} (hω : Nice ω) (hω' : Nice ω')
    (hs : SameHist s ω ω') : ∀ k : ℕ, (jt k ω ≤ s ∨ jt k ω' ≤ s) → jt k ω = jt k ω' := by
  have hmono := jt_mono hω.nonneg
  have hmono' := jt_mono hω'.nonneg
  have hnn : ∀ k, 0 ≤ jt k ω := fun k => by
    have := hmono (Nat.zero_le k); simp only [jt_zero] at this; exact this
  have hnn' : ∀ k, 0 ≤ jt k ω' := fun k => by
    have := hmono' (Nat.zero_le k); simp only [jt_zero] at this; exact this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hlt : jt k ω < jt (k + 1) ω := by rw [jt_succ]; linarith [hω.1 k]
    have hlt' : jt k ω' < jt (k + 1) ω' := by rw [jt_succ]; linarith [hω'.1 k]
    have hk' : jt k ω = jt k ω' := ih (by
      rcases hk with h | h
      · exact Or.inl (le_trans hlt.le h)
      · exact Or.inr (le_trans hlt'.le h))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have ha : jt (k + 1) ω ≤ s := by
        rcases hk with h' | h'
        · exact h'
        · linarith
      have e1 : njumps (jt (k + 1) ω) ω = k + 1 :=
        njumps_eq_of hω.nonneg le_rfl (by rw [jt_succ (k + 1)]; linarith [hω.1 (k + 1)])
      have e2 : njumps (jt (k + 1) ω) ω' = k :=
        njumps_eq_of hω'.nonneg (by rw [← hk']; exact hlt.le) h
      have := hs (jt (k + 1) ω) ⟨hnn _, ha⟩
      rw [e1, e2, Nat.bodd_succ] at this
      cases hb : k.bodd <;> simp [hb] at this
    · have ha : jt (k + 1) ω' ≤ s := by
        rcases hk with h' | h'
        · linarith
        · exact h'
      have e1 : njumps (jt (k + 1) ω') ω' = k + 1 :=
        njumps_eq_of hω'.nonneg le_rfl (by rw [jt_succ (k + 1)]; linarith [hω'.1 (k + 1)])
      have e2 : njumps (jt (k + 1) ω') ω = k :=
        njumps_eq_of hω.nonneg (by rw [hk']; exact hlt'.le) h
      have := hs (jt (k + 1) ω') ⟨hnn' _, ha⟩
      rw [e1, e2, Nat.bodd_succ] at this
      cases hb : k.bodd <;> simp [hb] at this

/-- Along paths of the canonical space, equal histories up to `s` have the same jump counts on
`[0, s]`. -/
lemma l13_njumps_eq_of_sameHist {s τ : ℝ} {ω ω' : Path} (hω : Nice ω) (hω' : Nice ω')
    (hs : SameHist s ω ω') (hτ : τ ∈ Icc 0 s) : njumps τ ω = njumps τ ω' := by
  obtain ⟨h1, h2⟩ := hω.njumps_spec hτ.1
  obtain ⟨n, hn⟩ : ∃ n, n = njumps τ ω := ⟨_, rfl⟩
  rw [← hn] at h1 h2 ⊢
  have hjt := l13_jt_eq_of_sameHist hω hω' hs
  have e1 : jt n ω' = jt n ω := (hjt n (Or.inl (le_trans h1 hτ.2))).symm
  have e2 : τ < jt (n + 1) ω' := by
    by_cases ha : jt (n + 1) ω' ≤ s
    · rw [← hjt (n + 1) (Or.inr ha)]; exact h2
    · push Not at ha; linarith [hτ.2]
  exact (njumps_eq_of hω'.nonneg (by rw [e1]; exact h1) e2).symm

/-- The indicator of no switch is a function of the history. -/
lemma l13_nsw_adapted {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) {ω ω' : Path} (hω : Nice ω)
    (hω' : Nice ω') (hs : SameHist s ω ω') : l13_nsw t s ω = l13_nsw t s ω' := by
  unfold l13_nsw
  rw [l13_njumps_eq_of_sameHist hω hω' hs ⟨le_trans ht hts, le_rfl⟩,
    l13_njumps_eq_of_sameHist hω hω' hs ⟨ht, hts⟩]

namespace Model

variable (M : Model)

/-! ## The clamped plan -/

/-- `c̄ = L_θ (Ā + y₂ K_R / r∞)`, a bound on optimal consumption on `[0, T]` from (14). -/
noncomputable def l13_cbar (A0 : ℝ) : ℝ :=
  M.Lth * (exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) + M.y true * (M.KR / M.rinf))

/-- The upper end of the clamp. -/
noncomputable def l13_cmax (A0 : ℝ) : ℝ := max (M.l13_cbar A0) M.l13_clow

/-- The clamped plan: on `[0, T]`, consumption clamped to `[c̲, c_max]`. -/
noncomputable def l13_clampC (A0 : ℝ) (c : ℝ → IState × Path → ℝ) (s : ℝ) (p : IState × Path) : ℝ :=
  if s ∈ Icc 0 M.T then max (min (c s p) (M.l13_cmax A0)) M.l13_clow else c s p

variable {M}
variable {c : ℝ → IState × Path → ℝ}

lemma l13_clow_le_cmax (A0 : ℝ) : M.l13_clow ≤ M.l13_cmax A0 := le_max_right _ _

lemma l13_cmax_pos (A0 : ℝ) : 0 < M.l13_cmax A0 := lt_of_lt_of_le l13_clow_pos (l13_clow_le_cmax A0)

lemma l13_clampC_ge {A0 s : ℝ} (hs : s ∈ Icc 0 M.T) (p : IState × Path) :
    M.l13_clow ≤ M.l13_clampC A0 c s p := by
  unfold l13_clampC; simp only [hs, ↓reduceIte]; exact le_max_right _ _

lemma l13_clampC_le {A0 s : ℝ} (hs : s ∈ Icc 0 M.T) (p : IState × Path) :
    M.l13_clampC A0 c s p ≤ M.l13_cmax A0 := by
  unfold l13_clampC; simp only [hs, ↓reduceIte]; exact max_le (min_le_right _ _) (l13_clow_le_cmax A0)

lemma l13_isPPlan_clampC (hc : IsPPlan c) (A0 : ℝ) : IsPPlan (M.l13_clampC A0 c) where
  meas := by
    have e : Function.uncurry (M.l13_clampC A0 c) = fun q =>
        if q.1 ∈ Icc 0 M.T then max (min (c q.1 q.2) (M.l13_cmax A0)) M.l13_clow else c q.1 q.2 := by
      funext q; rfl
    rw [e]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_fst)
      ((hc.meas.min measurable_const).max measurable_const) hc.meas
  nonneg := fun s p => by
    unfold l13_clampC; split_ifs
    · exact le_trans l13_clow_pos.le (le_max_right _ _)
    · exact hc.nonneg s p
  adapted := fun σ hσ x ω ω' hn hn' hs => by
    unfold l13_clampC; rw [hc.adapted σ hσ x ω ω' hn hn' hs]

/-- **The upper bound on `[0, T]`**, from (14) and the bound on wealth. -/
theorem l13_upper (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ M.l13_cbar A0 := by
  filter_upwards [lemma20_upper htail hsupp hc hf hJb hopt, ae_wealth_bounds hsupp hc hf]
    with q h1 h2 hq
  obtain ⟨hw1, hw2⟩ := h2 hq
  have hm := mr_le htail hq
  have hH := Hum_le htail hq (state q.2.1.2 q.1 q.2.2)
  have hpv := M.pvUnitM_le htail hq
  have hpos := M.add_Hum_pos htail hq (state q.2.1.2 q.1 q.2.2) hw1
  have hy := M.y_nonneg true
  unfold l13_cbar
  calc c q.1 q.2 ≤ M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1) := h1 hq
    _ ≤ M.Lth * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1) :=
        mul_le_mul_of_nonneg_right hm hpos.le
    _ ≤ M.Lth * (exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) +
          M.y true * (M.KR / M.rinf)) :=
        mul_le_mul_of_nonneg_left (add_le_add hw2 (le_trans hH
          (mul_le_mul_of_nonneg_left hpv hy))) M.Lth_pos.le

/-- The clamped plan agrees with the optimal plan almost everywhere. -/
theorem l13_clampC_ae_eq (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), M.l13_clampC A0 c q.1 q.2 = c q.1 q.2 := by
  filter_upwards [l13_step1 htail hsupp hc hf hJb hopt,
    l13_upper htail hsupp hc hf hJb hopt] with q h1 h2
  unfold l13_clampC
  split_ifs with hq
  · have h3 := h2 hq
    have h4 : c q.1 q.2 ≤ M.l13_cmax A0 := le_trans h3 (le_max_left _ _)
    rw [min_eq_left h4, max_eq_left h1]
  · rfl

/-- A plan equal almost everywhere to a feasible plan is feasible. -/
lemma l13_pfeasI_congr {ν : Measure IState} [IsProbabilityMeasure ν]
    {c c' : ℝ → IState × Path → ℝ} (hf : M.PFeasI ν c)
    (he : ∀ᵐ q ∂(M.pmeasI ν), c' q.1 q.2 = c q.1 q.2) : M.PFeasI ν c' := by
  have he' := ae_ae_swap (μ := volume.restrict (Ici (0:ℝ))) (ν := M.popP ν)
    (p := fun q => c' q.1 q.2 = c q.1 q.2) he
  filter_upwards [hf, he'] with p hp hep
  intro σ hσ
  rw [ae_restrict_iff' measurableSet_Ici] at hep
  have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc 0 σ → c' s p = c s p := by
    filter_upwards [hep] with s hs hsI using hs hsI.1.le
  have hI : IntervalIntegrable (fun s => c' s p) volume 0 σ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ]
    have h1 := (hp σ hσ).1
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ] at h1
    refine h1.congr_fun_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with s hs hsI using (hs hsI).symm
  have hw : M.pw c' σ p = M.pw c σ p := by
    rw [M.pw_eq, M.pw_eq]
    congr 2
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with s hs hsI
    rw [uIoc_of_le hσ] at hsI
    rw [hs hsI]
  exact ⟨hI, hw ▸ (hp σ hσ).2⟩

/-- The payoff depends on the plan only almost everywhere. -/
lemma l13_JI_congr {ν : Measure IState} {c c' : ℝ → IState × Path → ℝ}
    (he : ∀ᵐ q ∂(M.pmeasI ν), c' q.1 q.2 = c q.1 q.2) : M.JI ν c' = M.JI ν c := by
  classical
  have hp : M.prun c' =ᵐ[M.pmeasI ν] M.prun c := by
    filter_upwards [he] with q hq; unfold prun; rw [hq]
  have hpos : M.PPos (M.pmeasI ν) c' ↔ M.PPos (M.pmeasI ν) c := by
    constructor
    · intro h hγ
      filter_upwards [h hγ, he] with q hq heq
      rwa [← heq]
    · intro h hγ
      filter_upwards [h hγ, he] with q hq heq
      rwa [heq]
  have hint : Integrable (M.prun c') (M.pmeasI ν) ↔ Integrable (M.prun c) (M.pmeasI ν) :=
    integrable_congr hp
  unfold JI
  by_cases h : M.PPos (M.pmeasI ν) c ∧ Integrable (M.prun c) (M.pmeasI ν)
  · have h' : M.PPos (M.pmeasI ν) c' ∧ Integrable (M.prun c') (M.pmeasI ν) :=
      ⟨hpos.mpr h.1, hint.mpr h.2⟩
    simp only [h, h', and_self, ↓reduceIte, integral_congr_ae hp]
  · have h' : ¬ (M.PPos (M.pmeasI ν) c' ∧ Integrable (M.prun c') (M.pmeasI ν)) :=
      fun h' => h ⟨hpos.mp h'.1, hint.mp h'.2⟩
    simp only [h, h', ↓reduceIte]

/-- **The clamped plan is optimal.** -/
theorem l13_clampC_opt (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    IsPPlan (M.l13_clampC A0 c) ∧ M.PFeasI ν (M.l13_clampC A0 c) ∧ M.JI ν (M.l13_clampC A0 c) ≠ ⊥ ∧
      M.JI ν (M.l13_clampC A0 c) = M.VI ν := by
  have he := l13_clampC_ae_eq htail hsupp hc hf hJb hopt
  refine ⟨l13_isPPlan_clampC hc A0, l13_pfeasI_congr hf he, ?_, ?_⟩
  · rw [l13_JI_congr he]; exact hJb
  · rw [l13_JI_congr he]; exact hopt

/-! ## Integrability of bounded functions of dates in `[0, T]` -/

/-- A bounded measurable function of the date and the household that vanishes at dates outside
`[0, T]` is integrable. -/
lemma l13_integrable_of_bdd_dates {ν : Measure IState} [IsProbabilityMeasure ν]
    {f : ℝ × (IState × Path) → ℝ} (hm : Measurable f) {C : ℝ} (hb : ∀ q, |f q| ≤ C)
    (h0 : ∀ q, q.1 ∉ Icc 0 M.T → f q = 0) : Integrable f (M.pmeasI ν) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hb (0, Classical.arbitrary _))
  refine Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul (C * exp (M.ρ * M.T)))
    hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  by_cases hq : q.1 ∈ Icc 0 M.T
  · have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
      rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hq.2])
    rw [Real.norm_eq_abs]
    calc |f q| ≤ C * 1 := by rw [mul_one]; exact hb q
      _ ≤ C * (exp (M.ρ * M.T) * exp (-(M.ρ * q.1))) := mul_le_mul_of_nonneg_left hexp hC
      _ = _ := by ring
  · rw [h0 q hq, norm_zero]; positivity

/-! ## Moving consumption to a later date -/

variable (M) in
/-- Consumption at `s - d` of the households in `A`, carried to `s` at interest and weighted by
`w(s - d, s)`. -/
noncomputable def l13_mvD (A : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ)
    (w : ℝ → ℝ → Path → ℝ) (d s : ℝ) (p : IState × Path) : ℝ :=
  exp (M.R s - M.R (s - d)) * A.indicator (fun q => c q.1 q.2) (s - d, p) * w (s - d) s p.2

variable (M) in
/-- A set of dates in `(0, T - d]` and households from which consumption is moved: measurable
and nonanticipating. -/
structure L13MvSet (d : ℝ) (A : Set (ℝ × (IState × Path))) : Prop where
  meas : MeasurableSet A
  adapted : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
    ((τ, (x, ω)) ∈ A ↔ (τ, (x, ω')) ∈ A)
  dates : ∀ q ∈ A, q.1 ∈ Ioc 0 (M.T - d)

/-- A weight: a measurable function of two dates and the path, in `[0, 1]`, and a function of
the history up to the later date. -/
structure L13Weight (w : ℝ → ℝ → Path → ℝ) : Prop where
  meas : Measurable fun z : ℝ × ℝ × Path => w z.1 z.2.1 z.2.2
  nonneg : ∀ t s ω, 0 ≤ w t s ω
  le_one : ∀ t s ω, w t s ω ≤ 1
  adapted : ∀ t s, 0 ≤ t → t ≤ s → ∀ ω ω', Nice ω → Nice ω' → SameHist s ω ω' →
    w t s ω = w t s ω'

lemma l13_weight_nsw : L13Weight l13_nsw :=
  ⟨l13_measurable_nsw, l13_nsw_nonneg, l13_nsw_le_one, fun _ _ ht hts _ _ hω hω' hs =>
    l13_nsw_adapted ht hts hω hω' hs⟩

lemma l13_weight_one : L13Weight fun _ _ _ => (1:ℝ) :=
  ⟨measurable_const, fun _ _ _ => zero_le_one, fun _ _ _ => le_rfl,
    fun _ _ _ _ _ _ _ _ _ => rfl⟩

section Mv

variable {A : Set (ℝ × (IState × Path))} {w : ℝ → ℝ → Path → ℝ} {d : ℝ}

lemma l13_indA_nonneg (hc : IsPPlan c) (q : ℝ × (IState × Path)) :
    0 ≤ A.indicator (fun q => c q.1 q.2) q :=
  indicator_nonneg (fun q _ => hc.nonneg _ _) q

lemma l13_indA_eq_zero (hA : M.L13MvSet d A) {q : ℝ × (IState × Path)} (hq : q.1 ∉ Ioc 0 (M.T - d)) :
    A.indicator (fun q => c q.1 q.2) q = 0 :=
  indicator_of_notMem (fun h => hq (hA.dates q h)) _

lemma l13_indA_le (hA : M.L13MvSet d A) (hd : 0 ≤ d) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) (q : ℝ × (IState × Path)) :
    A.indicator (fun q => c q.1 q.2) q ≤ K := by
  by_cases hq : q ∈ A
  · rw [indicator_of_mem hq]
    have := hA.dates q hq
    exact hK q.1 ⟨this.1.le, by linarith [this.2]⟩ q.2
  · rw [indicator_of_notMem hq]; exact hK0

lemma l13_measurable_indA (hA : M.L13MvSet d A) (hc : IsPPlan c) :
    Measurable fun q : ℝ × (IState × Path) => A.indicator (fun q => c q.1 q.2) q :=
  hc.meas.indicator hA.meas

lemma l13_mvD_nonneg (hc : IsPPlan c) (hw : L13Weight w) (s : ℝ) (p : IState × Path) :
    0 ≤ M.l13_mvD A c w d s p :=
  mul_nonneg (mul_nonneg (exp_pos _).le (l13_indA_nonneg hc _)) (hw.nonneg _ _ _)

lemma l13_mvD_eq_zero (hA : M.L13MvSet d A) {s : ℝ} (hs : s ∉ Ioc d M.T) (p : IState × Path) :
    M.l13_mvD A c w d s p = 0 := by
  unfold l13_mvD
  rw [l13_indA_eq_zero hA (q := (s - d, p)) (fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩),
    mul_zero, zero_mul]

lemma l13_mvD_le (hA : M.L13MvSet d A) (hw : L13Weight w) (hd : 0 ≤ d) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) (s : ℝ) (p : IState × Path) (hc : IsPPlan c) :
    M.l13_mvD A c w d s p ≤ K * exp (M.rhat * d) := by
  unfold l13_mvD
  have h1 : exp (M.R s - M.R (s - d)) ≤ exp (M.rhat * d) := by
    refine exp_le_exp.mpr ?_
    have := M.R_lip s (s - d)
    rw [abs_le] at this
    have : |s - (s - d)| = d := by rw [sub_sub_cancel, abs_of_nonneg hd]
    nlinarith [M.rhat_nonneg]
  have h2 := l13_indA_le (c := c) (q := (s - d, p)) hA hd hK0 hK
  have h3 := l13_indA_nonneg (A := A) hc (s - d, p)
  have h4 := hw.le_one (s - d) s p.2
  have h5 := hw.nonneg (s - d) s p.2
  calc exp (M.R s - M.R (s - d)) * A.indicator (fun q => c q.1 q.2) (s - d, p) * w (s - d) s p.2
      ≤ exp (M.rhat * d) * K * 1 :=
        mul_le_mul (mul_le_mul h1 h2 h3 (exp_pos _).le) h4 h5
          (mul_nonneg (exp_pos _).le hK0)
    _ = K * exp (M.rhat * d) := by ring

lemma l13_measurable_mvD (hA : M.L13MvSet d A) (hc : IsPPlan c) (hw : L13Weight w) :
    Measurable (Function.uncurry (M.l13_mvD A c w d)) := by
  have h1 : Measurable fun q : ℝ × (IState × Path) => exp (M.R q.1 - M.R (q.1 - d)) :=
    ((M.continuous_R.measurable.comp measurable_fst).sub
      (M.continuous_R.measurable.comp (measurable_fst.sub_const d))).exp
  have h2 : Measurable fun q : ℝ × (IState × Path) =>
      A.indicator (fun q => c q.1 q.2) (q.1 - d, q.2) :=
    (l13_measurable_indA hA hc).comp ((measurable_fst.sub_const d).prodMk measurable_snd)
  have h3 : Measurable fun q : ℝ × (IState × Path) => w (q.1 - d) q.1 q.2.2 := by
    have hf1 : Measurable fun q : ℝ × (IState × Path) => q.1 - d := measurable_fst.sub_const d
    have := hw.meas.comp (hf1.prodMk (measurable_fst.prodMk measurable_snd.snd))
    simpa only [Function.comp_def] using this
  exact (h1.mul h2).mul h3

lemma l13_mvD_adapted (hA : M.L13MvSet d A) (hc : IsPPlan c) (hw : L13Weight w) (hd : 0 ≤ d) {σ : ℝ}
    (x : IState) {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω') (hs : SameHist σ ω ω') :
    M.l13_mvD A c w d σ (x, ω) = M.l13_mvD A c w d σ (x, ω') := by
  unfold l13_mvD
  by_cases hτ : 0 ≤ σ - d
  · have hs' := sameHist_mono hs (show σ - d ≤ σ by linarith)
    have hiff := hA.adapted (σ - d) hτ x ω ω' hn hn' hs'
    have hind : A.indicator (fun q => c q.1 q.2) (σ - d, (x, ω)) =
        A.indicator (fun q => c q.1 q.2) (σ - d, (x, ω')) := by
      by_cases hq : (σ - d, (x, ω)) ∈ A
      · rw [indicator_of_mem hq, indicator_of_mem (hiff.mp hq)]
        exact hc.adapted (σ - d) hτ x ω ω' hn hn' hs'
      · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (hiff.mpr h))]
    rw [hind, hw.adapted (σ - d) σ hτ (by linarith) ω ω' hn hn' hs]
  · rw [l13_indA_eq_zero hA (q := (σ - d, (x, ω))) (fun h => hτ h.1.le),
      l13_indA_eq_zero hA (q := (σ - d, (x, ω'))) (fun h => hτ h.1.le)]
    simp only [mul_zero, zero_mul]

lemma l13_intervalIntegrable_of_bdd {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ s, |f s| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable (ae_of_all _ fun s => by
    simp only [Real.norm_eq_abs]; exact le_trans (hb s) (le_abs_self C))

set_option maxHeartbeats 1000000 in
/-- At prices of date zero, the consumption moved to dates up to `σ` is at most the consumption
moved away by `σ`. -/
lemma l13_integral_mvD_le (hA : M.L13MvSet d A) (hc : IsPPlan c) (hw : L13Weight w) (hd : 0 ≤ d)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) {σ : ℝ} (hσ : 0 ≤ σ)
    (p : IState × Path) :
    ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.l13_mvD A c w d s p ≤
      ∫ t in (0:ℝ)..σ, exp (-M.R t) * A.indicator (fun q => c q.1 q.2) (t, p) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => exp (-M.R t) * A.indicator (fun q => c q.1 q.2) (t, p) :=
    ⟨_, rfl⟩
  have hgm : Measurable g := by
    have h1 : Measurable fun t => A.indicator (fun q => c q.1 q.2) (t, p) := by
      have := (l13_measurable_indA hA hc).comp (measurable_id.prodMk (measurable_const (a := p)))
      simpa only [Function.comp_def, id] using this
    rw [hg]
    exact (M.continuous_R.measurable.neg.exp).mul h1
  have hg0 : ∀ t, 0 ≤ g t := fun t => by
    rw [hg]; exact mul_nonneg (exp_pos _).le (l13_indA_nonneg hc _)
  have hgz : ∀ t, t ≤ 0 → g t = 0 := fun t ht => by
    rw [hg]; simp only
    rw [l13_indA_eq_zero hA (q := (t, p)) (fun h => absurd h.1 (not_lt.mpr ht)), mul_zero]
  have hgb : ∀ t, |g t| ≤ exp (M.rhat * M.T) * K := by
    intro t
    rw [abs_of_nonneg (hg0 t)]
    by_cases ht : t ∈ Ioc 0 (M.T - d)
    · rw [hg]; simp only
      have h1 : exp (-M.R t) ≤ exp (M.rhat * M.T) := by
        refine exp_le_exp.mpr ?_
        have := M.neg_R_le t ht.1.le
        have : M.rhat * t ≤ M.rhat * M.T :=
          mul_le_mul_of_nonneg_left (by linarith [ht.2]) M.rhat_nonneg
        linarith
      exact mul_le_mul h1 (l13_indA_le hA hd hK0 hK _) (l13_indA_nonneg hc _) (exp_pos _).le
    · rw [hg]; simp only
      rw [l13_indA_eq_zero hA (q := (t, p)) ht, mul_zero]
      exact mul_nonneg (exp_pos _).le hK0
  have hpt : ∀ s, exp (-M.R s) * M.l13_mvD A c w d s p ≤ g (s - d) := by
    intro s
    unfold l13_mvD
    rw [hg]; simp only
    have e : exp (-M.R s) * exp (M.R s - M.R (s - d)) = exp (-M.R (s - d)) := by
      rw [← exp_add]; congr 1; ring
    have h1 := hw.le_one (s - d) s p.2
    have h2 := mul_nonneg (exp_pos (-M.R (s - d))).le (l13_indA_nonneg (A := A) hc (s - d, p))
    calc exp (-M.R s) * (exp (M.R s - M.R (s - d)) * A.indicator (fun q => c q.1 q.2) (s - d, p) *
          w (s - d) s p.2)
        = exp (-M.R (s - d)) * A.indicator (fun q => c q.1 q.2) (s - d, p) * w (s - d) s p.2 := by
          rw [← e]; ring
      _ ≤ exp (-M.R (s - d)) * A.indicator (fun q => c q.1 q.2) (s - d, p) * 1 :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  have hmv0 : Measurable fun s => M.l13_mvD A c w d s p := by
    have := (l13_measurable_mvD hA hc hw).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this
  have hmv : Measurable fun s => exp (-M.R s) * M.l13_mvD A c w d s p :=
    (M.continuous_R.measurable.neg.exp).mul hmv0
  have hI1 : IntervalIntegrable (fun s => exp (-M.R s) * M.l13_mvD A c w d s p) volume 0 σ := by
    refine l13_intervalIntegrable_of_bdd hmv (C := exp (M.rhat * M.T) * K) (fun s => ?_) 0 σ
    rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (l13_mvD_nonneg hc hw s p))]
    exact le_trans (hpt s) (le_trans (le_abs_self _) (hgb (s - d)))
  have hI2 : IntervalIntegrable (fun s => g (s - d)) volume 0 σ :=
    l13_intervalIntegrable_of_bdd (hgm.comp (measurable_id.sub_const d)) (fun s => hgb (s - d)) 0 σ
  have hgI : IntegrableOn g (Ioc 0 σ) :=
    (l13_intervalIntegrable_of_bdd hgm hgb 0 σ).1
  calc ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.l13_mvD A c w d s p ≤ ∫ s in (0:ℝ)..σ, g (s - d) :=
        intervalIntegral.integral_mono_on hσ hI1 hI2 (fun s _ => hpt s)
    _ = ∫ t in (0 - d)..(σ - d), g t := intervalIntegral.integral_comp_sub_right g d
    _ ≤ ∫ t in (0:ℝ)..σ, g t := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le hσ]
        have e1 : ∫ t in Ioc (0 - d) (σ - d), g t = ∫ t in Ioc (0 - d) (σ - d) ∩ Ioc 0 σ, g t := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
            inter_subset_left
          intro t ht
          apply hgz
          by_contra hpos
          push Not at hpos
          exact ht.2 ⟨ht.1, ⟨hpos, by linarith [ht.1.2]⟩⟩
        rw [e1]
        exact setIntegral_mono_set hgI (ae_of_all _ fun t => hg0 t)
          (ae_of_all _ inter_subset_right)
    _ = ∫ t in (0:ℝ)..σ, exp (-M.R t) * A.indicator (fun q => c q.1 q.2) (t, p) := by rw [hg]

/-- **Integrals against the moved consumption are integrals at the earlier date.** -/
lemma l13_integral_mvD_shift {ν : Measure IState} [IsProbabilityMeasure ν] (hA : M.L13MvSet d A)
    (hd : 0 ≤ d) (G : ℝ × (IState × Path) → ℝ) :
    ∫ q, G q * M.l13_mvD A c w d q.1 q.2 ∂(M.pmeasI ν) =
      ∫ q, G (q.1 + d, q.2) * (exp (M.R (q.1 + d) - M.R q.1) *
        A.indicator (fun q => c q.1 q.2) q * w q.1 (q.1 + d) q.2.2) ∂(M.pmeasI ν) := by
  have hpm : M.pmeasI ν =
      ((volume : Measure ℝ).prod (M.popP ν)).restrict (Ici 0 ×ˢ univ) := by
    rw [pmeasI, ← Measure.prod_restrict, Measure.restrict_univ]
  have hL : ∀ q : ℝ × (IState × Path), q ∉ Ici (0:ℝ) ×ˢ (univ : Set (IState × Path)) →
      G q * M.l13_mvD A c w d q.1 q.2 = 0 := by
    intro q hq
    have : q.1 ∉ Ioc d M.T := fun h => hq ⟨le_trans hd h.1.le, trivial⟩
    rw [l13_mvD_eq_zero hA this, mul_zero]
  have hR : ∀ q : ℝ × (IState × Path), q ∉ Ici (0:ℝ) ×ˢ (univ : Set (IState × Path)) →
      G (q.1 + d, q.2) * (exp (M.R (q.1 + d) - M.R q.1) *
        A.indicator (fun q => c q.1 q.2) q * w q.1 (q.1 + d) q.2.2) = 0 := by
    intro q hq
    have : q.1 ∉ Ioc 0 (M.T - d) := fun h => hq ⟨h.1.le, trivial⟩
    rw [l13_indA_eq_zero hA this, mul_zero, zero_mul, mul_zero]
  rw [hpm, setIntegral_eq_integral_of_forall_compl_eq_zero hL,
    setIntegral_eq_integral_of_forall_compl_eq_zero hR]
  have hmp : MeasurePreserving (Prod.map (· + d) (id : IState × Path → IState × Path))
      ((volume : Measure ℝ).prod (M.popP ν)) ((volume : Measure ℝ).prod (M.popP ν)) :=
    (measurePreserving_add_right volume d).prod (MeasurePreserving.id _)
  have hemb : MeasurableEmbedding (Prod.map (· + d) (id : IState × Path → IState × Path)) :=
    (measurableEmbedding_addRight d).prodMap MeasurableEmbedding.id
  calc ∫ q, G q * M.l13_mvD A c w d q.1 q.2 ∂((volume : Measure ℝ).prod (M.popP ν))
      = ∫ q, G (Prod.map (· + d) id q) * M.l13_mvD A c w d (Prod.map (· + d) id q).1
          (Prod.map (· + d) (id : IState × Path → IState × Path) q).2
          ∂((volume : Measure ℝ).prod (M.popP ν)) :=
        (hmp.integral_comp hemb (fun q => G q * M.l13_mvD A c w d q.1 q.2)).symm
    _ = _ := by
        congr 1; funext q
        simp only [Prod.map, id, l13_mvD, add_sub_cancel_right, Prod.mk.eta]

end Mv

end Model

end MFG.Household
