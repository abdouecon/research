import MFGExistence.Deviation

/-!
# The deviation behind the upper bound (14) of Lemma 20

Let `c` be the optimal plan of the problem on `[0, ∞)` and `E` a nonanticipating set of dates in
`[0, T]` and households on which consumption lies in `[η, K]` (`DevSet`). The deviation
`upDev E c ε` consumes `(1 - ε) c` on `E` and spends the saving `ε c(τ)` made at a date `τ ∈ E`
after `τ` along the profile of a household without income, `m_r(τ) ψ_τ(s)`, whose present value
at `τ` is one. In total it adds `ε δ(s)` with `δ(s) = e^{g(s)} ∫₀ˢ 1_E c m_r e^{-g}`.

This file proves that the deviation is a feasible plan (`isPPlan_upDev`, `pfeasI_upDev`):
its wealth is the optimal wealth plus a nonnegative amount, by the product rule. The first order
condition is in `MFGExistence/Lemma20Upper.lean`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable (M : Model)

/-- A set of dates and households on which a deviation acts: measurable, nonanticipating, inside
`[0, T]`, with consumption in `[η, K]` and `η > 0`. -/
structure DevSet (c : ℝ → IState × Path → ℝ) (η K : ℝ) (E : Set (ℝ × (IState × Path))) :
    Prop where
  meas : MeasurableSet E
  adapted : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
    ((τ, (x, ω)) ∈ E ↔ (τ, (x, ω')) ∈ E)
  dates : ∀ q ∈ E, q.1 ∈ Icc 0 M.T
  cons : ∀ q ∈ E, η ≤ c q.1 q.2 ∧ c q.1 q.2 ≤ K
  pos : 0 < η
  le : η ≤ K

/-- The bound `|g| ≤ g_B` on `[0, T]`. -/
noncomputable def gB : ℝ := (M.rhat * M.T + M.ρ * M.T) / M.γ

lemma abs_gE_le {t : ℝ} (ht : t ∈ Icc 0 M.T) : |M.gE t| ≤ M.gB := by
  unfold gE gB
  rw [abs_div, abs_of_pos M.hγ]
  refine div_le_div_of_nonneg_right ?_ M.hγ.le
  have h1 := M.R_le t ht.1
  have h2 := M.neg_R_le t ht.1
  have h3 : M.rhat * t ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left ht.2 M.rhat_nonneg
  have h4 : M.ρ * t ≤ M.ρ * M.T := mul_le_mul_of_nonneg_left ht.2 M.hρ.le
  have h5 : 0 ≤ M.ρ * t := mul_nonneg M.hρ.le ht.1
  rw [abs_le]; constructor <;> nlinarith

/-- `e^{-ρ s + g(s)} ≤ e^{r̂ T/γ} e^{-ρ s}` for `s ≥ 0`. -/
lemma exp_rho_gE_le (htail : M.Tail) {s : ℝ} (hs : 0 ≤ s) :
    exp (-(M.ρ * s)) * exp (M.gE s) ≤ exp (M.rhat * M.T / M.γ) * exp (-(M.ρ * s)) := by
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (exp_pos _).le
  unfold gE
  rw [div_le_div_iff_of_pos_right M.hγ]
  have hR : M.R s ≤ M.rhat * M.T + M.rinf * s := by
    rcases le_total s M.T with h | h
    · have := M.R_le s hs
      have : M.rhat * s ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left h M.rhat_nonneg
      nlinarith [M.hrinf]
    · rw [M.R_tail htail h]
      have := M.R_le M.T M.hT.le
      nlinarith [M.hrinf, M.hT]
  nlinarith [M.hrinfρ]

/-! ## The deviation -/

/-- The saving at `τ`, in units of the profile: `1_E c(τ) m_r(τ) e^{-g(τ)}`. -/
noncomputable def upW (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) (τ : ℝ)
    (p : IState × Path) : ℝ :=
  E.indicator (fun q => c q.1 q.2 * M.mr q.1 * exp (-M.gE q.1)) (τ, p)

/-- Accumulated saving up to `s`. -/
noncomputable def upI (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) (s : ℝ)
    (p : IState × Path) : ℝ :=
  ∫ τ in (0:ℝ)..s, M.upW E c τ p

/-- Extra consumption at `s`: `δ(s) = e^{g(s)} ∫₀ˢ 1_E c m_r e^{-g}`. -/
noncomputable def upD (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) (s : ℝ)
    (p : IState × Path) : ℝ :=
  exp (M.gE s) * M.upI E c s p

/-- Consumption on `E`. -/
noncomputable def cE (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) (s : ℝ)
    (p : IState × Path) : ℝ :=
  E.indicator (fun q => c q.1 q.2) (s, p)

/-- **The deviation**: consume `(1 - ε) c` on `E`, and `ε δ` more. -/
noncomputable def upDev (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) (ε : ℝ)
    (s : ℝ) (p : IState × Path) : ℝ :=
  c s p - ε * cE E c s p + ε * M.upD E c s p

section Bounds

variable {M}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {η K : ℝ}

/-- The bound on the saving rate. -/
noncomputable def Wmax (M : Model) (K : ℝ) : ℝ := K * M.Lth * exp M.gB

lemma mr_nonneg (t : ℝ) : 0 ≤ M.mr t := by
  rw [M.mr_eq]
  exact inv_nonneg.mpr (setIntegral_nonneg measurableSet_Ioi fun _ _ => (exp_pos _).le)

lemma upW_nonneg (hc : IsPPlan c) (τ : ℝ) (p : IState × Path) : 0 ≤ M.upW E c τ p := by
  unfold upW
  refine indicator_nonneg (fun q _ => ?_) _
  exact mul_nonneg (mul_nonneg (hc.nonneg _ _) (mr_nonneg _)) (exp_pos _).le

lemma upW_le (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c) (τ : ℝ)
    (p : IState × Path) : M.upW E c τ p ≤ M.Wmax K := by
  have hK : 0 ≤ K := le_trans hE.pos.le hE.le
  have hW : 0 ≤ M.Wmax K := by
    unfold Wmax; exact mul_nonneg (mul_nonneg hK M.Lth_pos.le) (exp_pos _).le
  unfold upW
  by_cases hq : (τ, p) ∈ E
  · rw [indicator_of_mem hq]
    have hτ := hE.dates _ hq
    have hcK := (hE.cons _ hq).2
    have hm := mr_le htail hτ
    have hg : exp (-M.gE τ) ≤ exp M.gB :=
      exp_le_exp.mpr (by linarith [(abs_le.mp (M.abs_gE_le hτ)).1])
    unfold Wmax
    have h0 := hc.nonneg τ p
    have h1 := mr_nonneg (M := M) τ
    exact mul_le_mul (mul_le_mul hcK hm h1 hK) hg (exp_pos _).le (mul_nonneg hK M.Lth_pos.le)
  · rw [indicator_of_notMem hq]; exact hW

lemma upW_eq_zero (hE : M.DevSet c η K E) {τ : ℝ} (hτ : τ ∉ Icc 0 M.T) (p : IState × Path) :
    M.upW E c τ p = 0 := by
  unfold upW
  rw [indicator_of_notMem]
  intro hq
  exact hτ (hE.dates _ hq)

lemma measurable_upW (hE : M.DevSet c η K E) (hc : IsPPlan c) :
    Measurable (Function.uncurry (M.upW E c)) := by
  have h : Measurable fun q : ℝ × (IState × Path) => c q.1 q.2 * M.mr q.1 * exp (-M.gE q.1) :=
    (hc.meas.mul (M.measurable_mr.comp measurable_fst)).mul
      (M.continuous_gE.measurable.comp measurable_fst).neg.exp
  have e : Function.uncurry (M.upW E c) =
      E.indicator fun q => c q.1 q.2 * M.mr q.1 * exp (-M.gE q.1) := by
    funext q; rfl
  rw [e]
  exact h.indicator hE.meas

lemma intervalIntegrable_upW (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c)
    (p : IState × Path) (u w : ℝ) :
    IntervalIntegrable (fun τ => M.upW E c τ p) volume u w := by
  refine (intervalIntegrable_const (c := M.Wmax K)).mono_fun
    ((measurable_upW hE hc).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun τ => ?_)
  show ‖M.upW E c τ p‖ ≤ ‖M.Wmax K‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (upW_nonneg hc τ p),
    abs_of_nonneg (le_trans (upW_nonneg hc τ p) (upW_le htail hE hc τ p))]
  exact upW_le htail hE hc τ p

lemma upI_nonneg (hE : M.DevSet c η K E) (hc : IsPPlan c) (s : ℝ) (p : IState × Path) :
    0 ≤ M.upI E c s p := by
  unfold upI
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun τ _ => upW_nonneg hc τ p
  · rw [intervalIntegral.integral_of_ge hs, integral_Ioc_eq_integral_Ioo]
    have : ∫ τ in Ioo s 0, M.upW E c τ p = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ =>
        upW_eq_zero hE (fun h => absurd h.1 (not_le.mpr hτ.2)) p
    rw [this, neg_zero]

lemma upI_le (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c) (s : ℝ)
    (p : IState × Path) : M.upI E c s p ≤ M.Wmax K * M.T := by
  unfold upI
  rcases le_total s 0 with hs | hs
  · have := upI_nonneg hE hc s p
    unfold upI at this
    rw [intervalIntegral.integral_of_ge hs]
    have h0 : 0 ≤ ∫ τ in Ioc s 0, M.upW E c τ p :=
      setIntegral_nonneg measurableSet_Ioc fun τ _ => upW_nonneg hc τ p
    have hW : 0 ≤ M.Wmax K * M.T :=
      mul_nonneg (le_trans (upW_nonneg hc 0 p) (upW_le htail hE hc 0 p)) M.hT.le
    linarith
  · have hI := intervalIntegrable_upW htail hE hc p
    calc ∫ τ in (0:ℝ)..s, M.upW E c τ p ≤ ∫ τ in (0:ℝ)..(max s M.T), M.upW E c τ p := by
          refine intervalIntegral.integral_mono_interval le_rfl hs (le_max_left _ _)
            (ae_of_all _ fun τ => upW_nonneg hc τ p) (hI 0 (max s M.T))
      _ = ∫ τ in (0:ℝ)..M.T, M.upW E c τ p := by
          rcases le_total s M.T with h | h
          · rw [max_eq_right h]
          · rw [max_eq_left h, ← intervalIntegral.integral_add_adjacent_intervals (hI 0 M.T)
              (hI M.T s)]
            have : ∫ τ in M.T..s, M.upW E c τ p = 0 := by
              rw [intervalIntegral.integral_of_le h]
              refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
              exact upW_eq_zero hE (fun h' => absurd h'.2 (not_le.mpr hτ.1)) p
            rw [this, add_zero]
      _ ≤ ∫ _τ in (0:ℝ)..M.T, M.Wmax K :=
          intervalIntegral.integral_mono_on M.hT.le (hI 0 M.T) intervalIntegrable_const
            fun τ _ => upW_le htail hE hc τ p
      _ = M.Wmax K * M.T := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

lemma upD_nonneg (hE : M.DevSet c η K E) (hc : IsPPlan c) (s : ℝ) (p : IState × Path) :
    0 ≤ M.upD E c s p :=
  mul_nonneg (exp_pos _).le (upI_nonneg hE hc s p)

lemma cE_nonneg (hc : IsPPlan c) (s : ℝ) (p : IState × Path) : 0 ≤ cE E c s p := by
  unfold cE; exact indicator_nonneg (fun q _ => hc.nonneg _ _) _

lemma cE_le (hc : IsPPlan c) (s : ℝ) (p : IState × Path) : cE E c s p ≤ c s p := by
  unfold cE
  by_cases hq : (s, p) ∈ E
  · rw [indicator_of_mem hq]
  · rw [indicator_of_notMem hq]; exact hc.nonneg s p

lemma measurable_cE (hE : M.DevSet c η K E) (hc : IsPPlan c) :
    Measurable (Function.uncurry (cE E c)) := by
  have e : Function.uncurry (cE E c) = E.indicator fun q => c q.1 q.2 := by funext q; rfl
  rw [e]; exact hc.meas.indicator hE.meas

lemma measurable_upI (hE : M.DevSet c η K E) (hc : IsPPlan c) :
    Measurable (Function.uncurry (M.upI E c)) :=
  measurable_intervalIntegral_param' (measurable_upW hE hc)

lemma measurable_upD (hE : M.DevSet c η K E) (hc : IsPPlan c) :
    Measurable (Function.uncurry (M.upD E c)) :=
  (M.continuous_gE.measurable.comp measurable_fst).exp.mul (measurable_upI hE hc)

lemma upDev_ge (hE : M.DevSet c η K E) (hc : IsPPlan c) {ε : ℝ} (hε0 : 0 ≤ ε) (s : ℝ)
    (p : IState × Path) : (1 - ε) * c s p ≤ M.upDev E c ε s p := by
  unfold upDev
  have h1 := cE_le (E := E) hc s p
  have h2 := upD_nonneg hE hc s p
  nlinarith [mul_le_mul_of_nonneg_left h1 hε0, mul_nonneg hε0 h2]

/-- **The deviation is a plan.** -/
theorem isPPlan_upDev (hE : M.DevSet c η K E) (hc : IsPPlan c) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : IsPPlan (M.upDev E c ε) where
  meas := by
    have e : Function.uncurry (M.upDev E c ε) = fun q =>
        c q.1 q.2 - ε * Function.uncurry (cE E c) q + ε * Function.uncurry (M.upD E c) q := by
      funext q; rfl
    rw [e]
    exact (hc.meas.sub ((measurable_cE hE hc).const_mul ε)).add
      ((measurable_upD hE hc).const_mul ε)
  nonneg := fun s p =>
    le_trans (mul_nonneg (by linarith) (hc.nonneg s p)) (upDev_ge hE hc hε0 s p)
  adapted := by
    intro σ hσ x ω ω' hn hn' hs
    have hcE : cE E c σ (x, ω) = cE E c σ (x, ω') := by
      unfold cE
      by_cases hq : (σ, (x, ω)) ∈ E
      · have hq' := (hE.adapted σ hσ x ω ω' hn hn' hs).mp hq
        rw [indicator_of_mem hq, indicator_of_mem hq']
        exact hc.adapted σ hσ x ω ω' hn hn' hs
      · have hq' : (σ, (x, ω')) ∉ E := fun h => hq ((hE.adapted σ hσ x ω ω' hn hn' hs).mpr h)
        rw [indicator_of_notMem hq, indicator_of_notMem hq']
    have hW : ∀ τ ∈ Icc 0 σ, M.upW E c τ (x, ω) = M.upW E c τ (x, ω') := by
      intro τ hτ
      have hs' := sameHist_mono hs hτ.2
      unfold upW
      by_cases hq : (τ, (x, ω)) ∈ E
      · have hq' := (hE.adapted τ hτ.1 x ω ω' hn hn' hs').mp hq
        rw [indicator_of_mem hq, indicator_of_mem hq']
        simp only
        rw [hc.adapted τ hτ.1 x ω ω' hn hn' hs']
      · have hq' : (τ, (x, ω')) ∉ E := fun h =>
          hq ((hE.adapted τ hτ.1 x ω ω' hn hn' hs').mpr h)
        rw [indicator_of_notMem hq, indicator_of_notMem hq']
    have hI : M.upI E c σ (x, ω) = M.upI E c σ (x, ω') := by
      unfold upI
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hσ] at hτ
      exact hW τ hτ
    unfold upDev upD
    rw [hc.adapted σ hσ x ω ω' hn hn' hs, hcE, hI]

/-! ### Feasibility -/

lemma cE_le_K (hE : M.DevSet c η K E) (s : ℝ) (p : IState × Path) : cE E c s p ≤ K := by
  unfold cE
  by_cases hq : (s, p) ∈ E
  · rw [indicator_of_mem hq]; exact (hE.cons _ hq).2
  · rw [indicator_of_notMem hq]; exact le_trans hE.pos.le hE.le

lemma intervalIntegrable_cE (hE : M.DevSet c η K E) (hc : IsPPlan c) (p : IState × Path)
    (u w : ℝ) : IntervalIntegrable (fun s => cE E c s p) volume u w := by
  refine (intervalIntegrable_const (c := K)).mono_fun ((measurable_cE hE hc).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  show ‖cE E c s p‖ ≤ ‖K‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (cE_nonneg hc s p),
    abs_of_nonneg (le_trans hE.pos.le hE.le)]
  exact cE_le_K hE s p

lemma continuous_upI (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c)
    (p : IState × Path) : Continuous fun s => M.upI E c s p := by
  unfold upI
  exact intervalIntegral.continuous_primitive (intervalIntegrable_upW htail hE hc p) 0

lemma intervalIntegrable_upD (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c)
    (p : IState × Path) (u w : ℝ) : IntervalIntegrable (fun s => M.upD E c s p) volume u w :=
  ((M.continuous_gE.rexp).mul (continuous_upI htail hE hc p)).intervalIntegrable _ _

/-- The extra consumption up to `σ`, at prices of date zero, is at most the saving up to `σ`
(product rule). -/
lemma integral_upD_le (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c) {σ : ℝ}
    (hσ : 0 ≤ σ) (p : IState × Path) :
    ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.upD E c s p ≤
      ∫ s in (0:ℝ)..σ, exp (-M.R s) * cE E c s p := by
  have e1 : ∀ s, exp (-M.R s) * M.upD E c s p = exp (-M.Th s) * M.upI E c s p := by
    intro s; unfold upD; rw [← mul_assoc, ← exp_add]; congr 2; have := M.R_sub_Th s; linarith
  have hTh : ∀ u w, IntervalIntegrable (fun s => exp (-M.Th s)) volume u w :=
    fun u w => (M.continuous_Th.neg.rexp).intervalIntegrable _ _
  have hW := intervalIntegrable_upW htail hE hc p
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun s => ∫ u in (0:ℝ)..s, exp (-M.Th u) := ⟨_, rfl⟩
  have hAc : Continuous A := by rw [hA]; exact intervalIntegral.continuous_primitive hTh 0
  have hprod := integral_product_rule (hTh 0 σ) (hW 0 σ)
  -- `∫₀^σ e^{-Θ} ∫₀ˢ upW = ∫₀^σ (A(σ) - A(s)) upW(s)`
  have hI1 : IntervalIntegrable (fun s => exp (-M.Th s) * M.upI E c s p) volume 0 σ :=
    ((M.continuous_Th.neg.rexp).mul (continuous_upI htail hE hc p)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun s => A s * M.upW E c s p) volume 0 σ :=
    (hW 0 σ).continuousOn_mul hAc.continuousOn
  have hkey : ∫ s in (0:ℝ)..σ, exp (-M.Th s) * M.upI E c s p =
      ∫ s in (0:ℝ)..σ, (A σ - A s) * M.upW E c s p := by
    have h2 : ∫ s in (0:ℝ)..σ, (A σ - A s) * M.upW E c s p =
        A σ * M.upI E c σ p - ∫ s in (0:ℝ)..σ, A s * M.upW E c s p := by
      rw [show (fun s => (A σ - A s) * M.upW E c s p) =
        fun s => A σ * M.upW E c s p - A s * M.upW E c s p by funext s; ring,
        intervalIntegral.integral_sub ((hW 0 σ).const_mul _) hI2,
        intervalIntegral.integral_const_mul]
      rfl
    rw [h2]
    have h3 : A σ * M.upI E c σ p = ∫ s in (0:ℝ)..σ, (exp (-M.Th s) * M.upI E c s p +
        A s * M.upW E c s p) := by
      rw [hA]; unfold upI; exact hprod
    rw [h3, intervalIntegral.integral_add hI1 hI2]; ring
  calc ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.upD E c s p
      = ∫ s in (0:ℝ)..σ, (A σ - A s) * M.upW E c s p := by
        rw [← hkey]; exact intervalIntegral.integral_congr fun s _ => e1 s
    _ ≤ ∫ s in (0:ℝ)..σ, exp (-M.R s) * cE E c s p := by
        refine intervalIntegral.integral_mono_on hσ
          ((hW 0 σ).continuousOn_mul (continuous_const.sub hAc).continuousOn) ?_ (fun s hs => ?_)
        · exact (intervalIntegrable_cE hE hc p 0 σ).continuousOn_mul
            (M.continuous_R.neg.rexp).continuousOn
        · unfold upW cE
          by_cases hq : (s, p) ∈ E
          · rw [indicator_of_mem hq, indicator_of_mem hq]
            simp only
            have hτ := hE.dates _ hq
            have hm := mr_pos htail hτ
            have hcs := hc.nonneg s p
            -- `A(σ) - A(s) ≤ ∫_{(s,∞)} e^{-Θ} = e^{-Θ(s)} / m_r(s)`
            have hint : IntegrableOn (fun u => exp (-M.Th u)) (Ioi s) := by
              have hτ' : s ∈ Icc 0 M.T := hτ
              have : IntegrableOn (fun u => exp (-M.Th s) * exp (-(M.Th u - M.Th s))) (Ioi s) :=
                (integrableOn_exp_Th htail hτ').const_mul (exp (-M.Th s))
              refine this.congr_fun (fun u _ => ?_) measurableSet_Ioi
              show exp (-M.Th s) * exp (-(M.Th u - M.Th s)) = exp (-M.Th u)
              rw [← exp_add]; congr 1; ring
            have hle : A σ - A s ≤ exp (-M.Th s) * (M.mr s)⁻¹ := by
              rw [hA]
              rw [intervalIntegral.integral_interval_sub_left (hTh 0 σ) (hTh 0 s),
                intervalIntegral.integral_of_le hs.2]
              calc ∫ u in Ioc s σ, exp (-M.Th u) ≤ ∫ u in Ioi s, exp (-M.Th u) :=
                    setIntegral_mono_set hint (ae_of_all _ fun _ => (exp_pos _).le)
                      (ae_of_all _ fun u hu => Ioc_subset_Ioi_self hu)
                _ = exp (-M.Th s) * (M.mr s)⁻¹ := by
                    rw [← M.integral_exp_Th s, ← integral_const_mul]
                    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
                    rw [← exp_add]; congr 1; ring
            calc (A σ - A s) * (c s p * M.mr s * exp (-M.gE s))
                ≤ exp (-M.Th s) * (M.mr s)⁻¹ * (c s p * M.mr s * exp (-M.gE s)) :=
                  mul_le_mul_of_nonneg_right hle
                    (mul_nonneg (mul_nonneg hcs hm.le) (exp_pos _).le)
              _ = exp (-M.R s) * c s p := by
                  have e : exp (-M.Th s) * exp (-M.gE s) = exp (-M.R s) := by
                    rw [← exp_add]; congr 1; have := M.R_sub_Th s; linarith
                  field_simp
                  rw [← e]; ring
          · rw [indicator_of_notMem hq, indicator_of_notMem hq]; simp

lemma pw_upDev (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c) {ε σ : ℝ}
    {p : IState × Path} (hcI : IntervalIntegrable (fun s => c s p) volume 0 σ) :
    M.pw (M.upDev E c ε) σ p = M.pw c σ p + ε * exp (M.R σ) *
      ((∫ s in (0:ℝ)..σ, exp (-M.R s) * cE E c s p) -
        ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.upD E c s p) := by
  rw [M.pw_eq, M.pw_eq]
  have hR := (M.continuous_R.neg.rexp).continuousOn (s := uIcc 0 σ)
  have hy := M.intervalIntegrable_ey p.1.2 p.2 0 σ
  have hcR : IntervalIntegrable (fun s => exp (-M.R s) * c s p) volume 0 σ :=
    hcI.continuousOn_mul hR
  have hcE : IntervalIntegrable (fun s => exp (-M.R s) * cE E c s p) volume 0 σ :=
    (intervalIntegrable_cE hE hc p 0 σ).continuousOn_mul hR
  have hD : IntervalIntegrable (fun s => exp (-M.R s) * M.upD E c s p) volume 0 σ :=
    (intervalIntegrable_upD htail hE hc p 0 σ).continuousOn_mul hR
  have e1 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - M.upDev E c ε s p) =
      (∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p)) +
        ε * ((∫ s in (0:ℝ)..σ, exp (-M.R s) * cE E c s p) -
          ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.upD E c s p) := by
    have e2 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) =
        (∫ s in (0:ℝ)..σ, exp (-M.R s) * M.y (state p.1.2 s p.2)) -
          ∫ s in (0:ℝ)..σ, exp (-M.R s) * c s p := by
      rw [← intervalIntegral.integral_sub hy hcR]; congr 1; funext s; ring
    have e3 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - M.upDev E c ε s p) =
        (∫ s in (0:ℝ)..σ, exp (-M.R s) * M.y (state p.1.2 s p.2)) -
          (∫ s in (0:ℝ)..σ, exp (-M.R s) * c s p) +
          ε * (∫ s in (0:ℝ)..σ, exp (-M.R s) * cE E c s p) -
          ε * (∫ s in (0:ℝ)..σ, exp (-M.R s) * M.upD E c s p) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hy hcR,
        ← intervalIntegral.integral_add (hy.sub hcR) (hcE.const_mul ε),
        ← intervalIntegral.integral_sub ((hy.sub hcR).add (hcE.const_mul ε)) (hD.const_mul ε)]
      congr 1; funext s; unfold upDev; ring
    rw [e3, e2]; ring
  rw [e1]; ring

/-- **The deviation keeps wealth above the limit**: its wealth is at least the optimal wealth. -/
theorem pfeasI_upDev (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c) {ε : ℝ}
    (hε0 : 0 ≤ ε) {ν : Measure IState} (hf : M.PFeasI ν c) : M.PFeasI ν (M.upDev E c ε) := by
  filter_upwards [hf] with p hp σ hσ
  obtain ⟨hI, hw⟩ := hp σ hσ
  refine ⟨?_, ?_⟩
  · have e : (fun s => M.upDev E c ε s p) = fun s =>
        c s p - ε * cE E c s p + ε * M.upD E c s p := rfl
    rw [e]
    exact (hI.sub ((intervalIntegrable_cE hE hc p 0 σ).const_mul ε)).add
      ((intervalIntegrable_upD htail hE hc p 0 σ).const_mul ε)
  · rw [pw_upDev htail hE hc hI]
    have h1 := integral_upD_le htail hE hc hσ p
    have h2 : 0 ≤ ε * exp (M.R σ) * ((∫ s in (0:ℝ)..σ, exp (-M.R s) * cE E c s p) -
        ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.upD E c s p) :=
      mul_nonneg (mul_nonneg hε0 (exp_pos _).le) (by linarith)
    linarith

/-! ### The payoff of the deviation -/

lemma ae_pmeasI_nonneg (ν : Measure IState) [IsProbabilityMeasure ν] :
    ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 := by
  have hm : MeasurableSet {q : ℝ × (IState × Path) | 0 ≤ q.1} :=
    measurable_fst measurableSet_Ici
  rw [pmeasI, Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [ae_restrict_mem measurableSet_Ici] with σ hσ
  exact ae_of_all _ fun _ => hσ

lemma integrable_upD_rho (htail : M.Tail) (hE : M.DevSet c η K E) (hc : IsPPlan c)
    {ν : Measure IState} [IsProbabilityMeasure ν] :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2)
      (M.pmeasI ν) := by
  have hm : Measurable fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * M.upD E c q.1 q.2 :=
    (measurable_fst.const_mul M.ρ).neg.exp.mul (measurable_upD hE hc)
  refine Integrable.mono' (((M.integrable_exp_pmeasI (ν := ν)).const_mul
    (exp (M.rhat * M.T / M.γ) * (M.Wmax K * M.T)))) hm.aestronglyMeasurable ?_
  filter_upwards [M.ae_pmeasI_nonneg ν] with q hq
  have h0 := upD_nonneg hE hc q.1 q.2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le h0)]
  have h1 := M.exp_rho_gE_le htail hq
  have h2 := upI_le htail hE hc q.1 q.2
  have h3 := upI_nonneg hE hc q.1 q.2
  unfold upD
  calc exp (-(M.ρ * q.1)) * (exp (M.gE q.1) * M.upI E c q.1 q.2)
      = exp (-(M.ρ * q.1)) * exp (M.gE q.1) * M.upI E c q.1 q.2 := by ring
    _ ≤ exp (M.rhat * M.T / M.γ) * exp (-(M.ρ * q.1)) * (M.Wmax K * M.T) :=
        mul_le_mul h1 h2 h3 (by positivity)
    _ = exp (M.rhat * M.T / M.γ) * (M.Wmax K * M.T) * exp (-(M.ρ * q.1)) := by ring

end Bounds

section Payoff

variable {M}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {η K : ℝ}

/-- Along the deviation, utility lies between `u((1-ε)c)` and `H̃(1) + c + δ`. -/
lemma util_upDev_bounds (hE : M.DevSet c η K E) (hc : IsPPlan c) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {s : ℝ} {p : IState × Path} (hpos : 1 ≤ M.γ → 0 < c s p) :
    util M.γ ((1 - ε) * c s p) ≤ util M.γ (M.upDev E c ε s p) ∧
      util M.γ (M.upDev E c ε s p) ≤ hstar M.γ 1 + c s p + M.upD E c s p := by
  have hge := upDev_ge hE hc hε0 s p
  have hc0 := hc.nonneg s p
  have hD := upD_nonneg hE hc s p
  have hcE := cE_nonneg (E := E) hc s p
  have hdev0 : 0 ≤ M.upDev E c ε s p := le_trans (mul_nonneg (by linarith) hc0) hge
  constructor
  · rcases eq_or_lt_of_le hc0 with h0 | h0
    · -- `c = 0`, only possible when `γ < 1`
      have hγ : M.γ < 1 := by
        by_contra h; push Not at h; exact absurd (hpos h) (by rw [← h0]; exact lt_irrefl 0)
      rw [← h0, mul_zero, util_zero_of_lt_one hγ, util_ne_one hγ.ne]
      exact div_nonneg (Real.rpow_nonneg hdev0 _) (by linarith)
    · exact util_mono M.hγ (mul_pos (by linarith) h0) hge
  · have hpos' : 1 ≤ M.γ → 0 < M.upDev E c ε s p := fun h =>
      lt_of_lt_of_le (mul_pos (by linarith) (hpos h)) hge
    have h1 := util_sub_le_hstar M.hγ one_pos hdev0 hpos'
    have h2 : M.upDev E c ε s p ≤ c s p + M.upD E c s p := by
      unfold upDev; nlinarith [mul_nonneg hε0 hcE, mul_le_mul_of_nonneg_right hε1.le hD]
    linarith

lemma integrable_util_scale {ν : Measure IState} [IsProbabilityMeasure ν] (hc : IsPPlan c)
    (hpos : M.PPos (M.pmeasI ν) c) (hi : Integrable (M.prun c) (M.pmeasI ν)) {ε : ℝ}
    (hε1 : ε < 1) :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      util M.γ ((1 - ε) * c q.1 q.2)) (M.pmeasI ν) := by
  by_cases hγ : M.γ = 1
  · have hp := hpos (le_of_eq hγ.symm)
    refine ((M.integrable_exp_pmeasI.const_mul (Real.log (1 - ε))).add hi).congr ?_
    filter_upwards [hp] with q hq
    simp only [prun, Pi.add_apply]
    rw [hγ, util_one, util_one, Real.log_mul (by linarith) hq.ne']; ring
  · refine (hi.const_mul ((1 - ε) ^ (1 - M.γ))).congr (ae_of_all _ fun q => ?_)
    simp only [prun]
    rw [util_ne_one hγ, util_ne_one hγ, Real.mul_rpow (by linarith) (hc.nonneg _ _)]; ring

/-- A deviation from an optimal plan does not raise the payoff. -/
lemma integral_prun_le_of_opt {ν : Measure IState} {c c' : ℝ → IState × Path → ℝ}
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) (hc' : IsPPlan c') (hf' : M.PFeasI ν c')
    (hp' : M.PPos (M.pmeasI ν) c') (hi' : Integrable (M.prun c') (M.pmeasI ν)) :
    ∫ q, M.prun c' q ∂(M.pmeasI ν) ≤ ∫ q, M.prun c q ∂(M.pmeasI ν) := by
  obtain ⟨hp, hi⟩ := M.JI_ne_bot hJb
  have h := M.JI_le_VI hc' hf'
  rw [← hopt, M.JI_eq hp' hi', M.JI_eq hp hi] at h
  exact EReal.coe_le_coe_iff.mp h

end Payoff

/-! ### Concavity bounds -/

/-- Off `E`: `u(x + ε d) - u(x) ≥ ε (x + ε d)^{-γ} d`. -/
lemma util_add_ge {γ x d ε : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hε : 0 < ε)
    (hpos : 1 ≤ γ → 0 < x) :
    ε * ((x + ε * d) ^ (-γ) * d) ≤ util γ (x + ε * d) - util γ x := by
  rcases eq_or_lt_of_le (add_nonneg hx (mul_nonneg hε.le hd) : 0 ≤ x + ε * d) with h0 | h0
  · have hx0 : x = 0 := by nlinarith [mul_nonneg hε.le hd]
    have hd0 : d = 0 := by
      have : ε * d = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hε.ne'
      · exact h
    subst hx0; subst hd0; simp
  · have := util_le_tangent hγ h0 hx hpos
    nlinarith

/-- On `E`: `u((1-ε)x + ε d) - u(x) ≥ ε ((…)^{-γ} d - (1-ε)^{-γ} x^{1-γ})`. -/
lemma util_dev_ge {γ x d ε : ℝ} (hγ : 0 < γ) (hx : 0 < x) (hd : 0 ≤ d) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ε * ((x - ε * x + ε * d) ^ (-γ) * d - (1 - ε) ^ (-γ) * x ^ (1 - γ)) ≤
      util γ (x - ε * x + ε * d) - util γ x := by
  have hy : 0 < (1 - ε) * x := mul_pos (by linarith) hx
  have hdev : 0 < x - ε * x + ε * d := by nlinarith [mul_nonneg hε0.le hd]
  have h1 := util_le_tangent hγ hdev hy.le (fun _ => hy)
  have h2 := util_le_tangent hγ hy hx.le (fun _ => hx)
  have e : ((1 - ε) * x) ^ (-γ) * (x - (1 - ε) * x) = ε * ((1 - ε) ^ (-γ) * x ^ (1 - γ)) := by
    rw [Real.mul_rpow (by linarith) hx.le, ← rpow_neg_mul_self hx]; ring
  have e2 : (1 - ε) * x - (x - ε * x + ε * d) = -(ε * d) := by ring
  rw [e2] at h1
  nlinarith

section FOC

variable {M}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {η K : ℝ}

/-- The utility gained on `E`. -/
noncomputable def LE (M : Model) (ν : Measure IState) (E : Set (ℝ × (IState × Path)))
    (c : ℝ → IState × Path → ℝ) : ℝ :=
  ∫ q, E.indicator (fun q => exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (1 - M.γ)) q ∂(M.pmeasI ν)

lemma integrable_LE (hE : M.DevSet c η K E) (hc : IsPPlan c) {ν : Measure IState}
    [IsProbabilityMeasure ν] :
    Integrable (E.indicator fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (1 - M.γ)) (M.pmeasI ν) := by
  have hm : Measurable (E.indicator fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (1 - M.γ)) :=
    (((measurable_fst.const_mul M.ρ).neg.exp).mul (hc.meas.pow_const _)).indicator hE.meas
  obtain ⟨Cb, hCb⟩ : ∃ Cb, Cb = (η ^ (1 - M.γ) + K ^ (1 - M.γ)) * exp (M.ρ * M.T) := ⟨_, rfl⟩
  refine Integrable.mono' ((M.integrable_exp_pmeasI (ν := ν)).const_mul Cb)
    hm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  by_cases hq : q ∈ E
  · rw [indicator_of_mem hq]
    have hτ := hE.dates q hq
    obtain ⟨h1, h2⟩ := hE.cons q hq
    have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos h1
    have hpow : c q.1 q.2 ^ (1 - M.γ) ≤ η ^ (1 - M.γ) + K ^ (1 - M.γ) := by
      rcases le_total 0 (1 - M.γ) with hp | hp
      · have := Real.rpow_le_rpow hcpos.le h2 hp
        have := Real.rpow_nonneg hE.pos.le (1 - M.γ); linarith
      · have := Real.rpow_le_rpow_of_nonpos hE.pos h1 hp
        have := Real.rpow_nonneg (le_trans hE.pos.le hE.le) (1 - M.γ); linarith
    have hexp : 1 ≤ exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by
      rw [← exp_add]; exact one_le_exp (by nlinarith [M.hρ, hτ.2])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (Real.rpow_nonneg hcpos.le _)),
      hCb]
    have hP : 0 ≤ c q.1 q.2 ^ (1 - M.γ) := Real.rpow_nonneg hcpos.le _
    have hS : 0 ≤ η ^ (1 - M.γ) + K ^ (1 - M.γ) :=
      add_nonneg (Real.rpow_nonneg hE.pos.le _) (Real.rpow_nonneg (le_trans hE.pos.le hE.le) _)
    have he := exp_pos (-(M.ρ * q.1))
    have hT1 : 1 ≤ exp (M.ρ * M.T) := one_le_exp (mul_nonneg M.hρ.le M.hT.le)
    calc exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (1 - M.γ)
        ≤ exp (-(M.ρ * q.1)) * (η ^ (1 - M.γ) + K ^ (1 - M.γ)) :=
          mul_le_mul_of_nonneg_left hpow he.le
      _ ≤ exp (-(M.ρ * q.1)) * ((η ^ (1 - M.γ) + K ^ (1 - M.γ)) * exp (M.ρ * M.T)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hS hT1) he.le
      _ = (η ^ (1 - M.γ) + K ^ (1 - M.γ)) * exp (M.ρ * M.T) * exp (-(M.ρ * q.1)) := by ring
  · rw [indicator_of_notMem hq, norm_zero]
    rw [hCb]
    exact mul_nonneg (mul_nonneg (add_nonneg (Real.rpow_nonneg hE.pos.le _)
      (Real.rpow_nonneg (le_trans hE.pos.le hE.le) _)) (exp_pos _).le) (exp_pos _).le

/-- **The first order condition of the deviation**, for a fixed `ε ∈ (0, 1/2]`:
`E ∫ e^{-ρs} (c_ε)^{-γ} δ ≤ (1-ε)^{-γ} E ∫_E e^{-ρs} c^{1-γ}`. -/
theorem foc_upDev (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.DevSet c η K E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
        (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2)) (M.pmeasI ν) ∧
      ∫ q, exp (-(M.ρ * q.1)) * (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2)
        ∂(M.pmeasI ν) ≤ (1 - ε) ^ (-M.γ) * M.LE ν E c := by
  obtain ⟨hp, hi⟩ := M.JI_ne_bot hJb
  have hε1' : ε < 1 := by linarith
  have hP := isPPlan_upDev hE hc hε0.le hε1'.le
  have hF := pfeasI_upDev htail hE hc hε0.le hf
  have hposq : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < c q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hp hγ] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  have hPos : M.PPos (M.pmeasI ν) (M.upDev E c ε) := by
    intro hγ
    filter_upwards [hp hγ] with q hq
    exact lt_of_lt_of_le (mul_pos (by linarith) hq) (upDev_ge hE hc hε0.le q.1 q.2)
  -- integrability of the payoff of the deviation
  have hLo := integrable_util_scale hc hp hi hε1'
  have hUp : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      (hstar M.γ 1 + c q.1 q.2 + M.upD E c q.1 q.2)) (M.pmeasI ν) := by
    have h1 := M.integrable_exp_pmeasI (ν := ν)
    have h2 := (M.discCons htail hsupp hc hf).1
    have h3 := integrable_upD_rho htail hE hc (ν := ν)
    refine ((h1.const_mul (hstar M.γ 1)).add (h2.add h3)).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.add_apply]; ring
  have hiE : Integrable (M.prun (M.upDev E c ε)) (M.pmeasI ν) := by
    refine Integrable.mono' (hLo.abs.add hUp.abs) (M.measurable_prun hP.meas).aestronglyMeasurable ?_
    filter_upwards [hposq] with q hq
    obtain ⟨h1, h2⟩ := util_upDev_bounds hE hc hε0.le hε1' hq
    have he := exp_pos (-(M.ρ * q.1))
    have hlo : exp (-(M.ρ * q.1)) * util M.γ ((1 - ε) * c q.1 q.2) ≤ M.prun (M.upDev E c ε) q :=
      mul_le_mul_of_nonneg_left h1 he.le
    have hup : M.prun (M.upDev E c ε) q ≤
        exp (-(M.ρ * q.1)) * (hstar M.γ 1 + c q.1 q.2 + M.upD E c q.1 q.2) :=
      mul_le_mul_of_nonneg_left h2 he.le
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    exact le_trans (abs_le_max_abs_abs hlo hup) (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have hopt' := integral_prun_le_of_opt hJb hopt hP hF hPos hiE
  -- the pointwise bound
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ × (IState × Path) → ℝ, Bf = fun q =>
      (1 - ε) ^ (-M.γ) * E.indicator (fun q => exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (1 - M.γ)) q :=
    ⟨_, rfl⟩
  have hBi : Integrable Bf (M.pmeasI ν) := by rw [hBf]; exact (integrable_LE hE hc).const_mul _
  have hAm : Measurable fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2) :=
    (measurable_fst.const_mul M.ρ).neg.exp.mul ((hP.meas.pow_const _).mul (measurable_upD hE hc))
  have hpt : ∀ᵐ q ∂(M.pmeasI ν), exp (-(M.ρ * q.1)) *
      (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2) ≤
        (M.prun (M.upDev E c ε) q - M.prun c q) / ε + Bf q := by
    filter_upwards [hposq] with q hq
    have he := exp_pos (-(M.ρ * q.1))
    have hD := upD_nonneg hE hc q.1 q.2
    rw [hBf]
    simp only [prun]
    by_cases hqE : q ∈ E
    · have hcE : cE E c q.1 q.2 = c q.1 q.2 := by
        unfold cE; rw [indicator_of_mem hqE]
      have hcpos : 0 < c q.1 q.2 := lt_of_lt_of_le hE.pos (hE.cons q hqE).1
      have key := util_dev_ge M.hγ hcpos hD hε0 hε1'
      have hdev : M.upDev E c ε q.1 q.2 = c q.1 q.2 - ε * c q.1 q.2 + ε * M.upD E c q.1 q.2 := by
        unfold upDev; rw [hcE]
      rw [indicator_of_mem hqE, hdev]
      have h := mul_le_mul_of_nonneg_left key he.le
      rw [← sub_le_iff_le_add, le_div_iff₀ hε0]
      linarith
    · have hcE : cE E c q.1 q.2 = 0 := by
        unfold cE; rw [indicator_of_notMem hqE]
      have key := util_add_ge M.hγ (hc.nonneg q.1 q.2) hD hε0 hq
      have hdev : M.upDev E c ε q.1 q.2 = c q.1 q.2 + ε * M.upD E c q.1 q.2 := by
        unfold upDev; rw [hcE]; ring
      rw [indicator_of_notMem hqE, hdev, mul_zero, add_zero, le_div_iff₀ hε0]
      have h := mul_le_mul_of_nonneg_left key he.le
      linarith
  have hA0 : ∀ q : ℝ × (IState × Path), 0 ≤ exp (-(M.ρ * q.1)) *
      (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2) := fun q =>
    mul_nonneg (exp_pos _).le (mul_nonneg (Real.rpow_nonneg (hP.nonneg _ _) _)
      (upD_nonneg hE hc _ _))
  have hdiffI : Integrable (fun q => (M.prun (M.upDev E c ε) q - M.prun c q) / ε)
      (M.pmeasI ν) := (hiE.sub hi).div_const ε
  have hsubI : Integrable (fun q => M.prun (M.upDev E c ε) q - M.prun c q) (M.pmeasI ν) :=
    hiE.sub hi
  have hboundI : Integrable (fun q => (M.prun (M.upDev E c ε) q - M.prun c q) / ε + Bf q)
      (M.pmeasI ν) := hdiffI.add hBi
  have hAi : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2)) (M.pmeasI ν) := by
    refine Integrable.mono' hboundI hAm.aestronglyMeasurable ?_
    filter_upwards [hpt] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hA0 q)]; exact hq
  refine ⟨hAi, ?_⟩
  calc ∫ q, exp (-(M.ρ * q.1)) * (M.upDev E c ε q.1 q.2 ^ (-M.γ) * M.upD E c q.1 q.2)
        ∂(M.pmeasI ν) ≤ ∫ q, ((M.prun (M.upDev E c ε) q - M.prun c q) / ε + Bf q)
          ∂(M.pmeasI ν) := integral_mono_ae hAi hboundI hpt
    _ = (∫ q, M.prun (M.upDev E c ε) q ∂(M.pmeasI ν) - ∫ q, M.prun c q ∂(M.pmeasI ν)) / ε +
          ∫ q, Bf q ∂(M.pmeasI ν) := by
        rw [integral_add hdiffI hBi, integral_div, integral_sub hiE hi]
    _ ≤ 0 / ε + ∫ q, Bf q ∂(M.pmeasI ν) := by
        gcongr; linarith
    _ = (1 - ε) ^ (-M.γ) * M.LE ν E c := by
        rw [zero_div, zero_add, hBf, integral_const_mul]; rfl

end FOC

end Model

end MFG.Household
