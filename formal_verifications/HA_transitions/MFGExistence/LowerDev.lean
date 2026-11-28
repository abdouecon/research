import MFGExistence.Lemma20Upper

/-!
# The deviation behind the lower bounds of Lemmas 2, 7 and 20

Let `c` be the optimal plan of the problem on `[0, ∞)`, `β ≤ 0` a base with `β ≥ a̲` and
`y + r β ≥ 0` (`β = a̲` for Lemmas 7 and 20, `β = 0` for Lemma 2), and `E` a nonanticipating set of
dates in `[0, T]` and households on which wealth above the base, `b = a - β`, lies in `[η, K₂]`
(`LowSet`). The deviation `lwDev E c β ε` consumes `ε b` more at the dates of `E` and scales all
consumption by `1 - ε I(s)`, where `I(s) = ∫₀ˢ 1_E` is the time already spent in `E`:
`c_ε = (1 - ε I) c + ε 1_E b`. This is the global form of the paper's deviation "consume more now
and scale the future": scaling preserves feasibility because income above the base is nonnegative,
and wealth above the base satisfies `b_ε ≥ (1 - ε I) b` (`pw_lwDev_ge`, by the product rule).

The first order condition, in the limit `ε → 0` (`foc_lwDev_lim`), is
`E ∫ e^{-ρs} 1_E b u'(c) ≤ E ∫ e^{-ρs} I(s) c(s)^{1-γ} ds`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

variable (M : Model)

/-- A set of dates and households for the scaling deviation: measurable, nonanticipating, inside
`[0, T]`, with wealth above the base in `[η, K₂]` and `η > 0`. -/
structure LowSet (c : ℝ → IState × Path → ℝ) (β η K2 : ℝ) (E : Set (ℝ × (IState × Path))) :
    Prop where
  meas : MeasurableSet E
  adapted : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
    ((τ, (x, ω)) ∈ E ↔ (τ, (x, ω')) ∈ E)
  dates : ∀ q ∈ E, q.1 ∈ Icc 0 M.T
  wealth : ∀ q ∈ E, η ≤ M.pw c q.1 q.2 - β ∧ M.pw c q.1 q.2 - β ≤ K2
  pos : 0 < η
  le : η ≤ K2

/-- Time spent in `E` up to `s`: `I(s) = ∫₀ˢ 1_E`. -/
noncomputable def lwI (E : Set (ℝ × (IState × Path))) (s : ℝ) (p : IState × Path) : ℝ :=
  ∫ τ in (0:ℝ)..s, E.indicator (fun _ => (1:ℝ)) (τ, p)

/-- Wealth above the base on `E`. -/
noncomputable def lwB (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ) (β s : ℝ)
    (p : IState × Path) : ℝ :=
  E.indicator (fun q => M.pw c q.1 q.2 - β) (s, p)

/-- **The scaling deviation** `c_ε = (1 - ε I) c + ε 1_E (a - β)`. -/
noncomputable def lwDev (E : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ)
    (β ε s : ℝ) (p : IState × Path) : ℝ :=
  (1 - ε * lwI E s p) * c s p + ε * M.lwB E c β s p

/-- Wealth above a base, deflated to date zero:
`e^{-R(σ)} (a(σ) - β) = (a₀ - β) + ∫₀^σ e^{-R} (y + r β - c)`. -/
lemma pw_base (c : ℝ → IState × Path → ℝ) (p : IState × Path) (β σ : ℝ)
    (hI : IntervalIntegrable (fun s => c s p) volume 0 σ) :
    exp (-M.R σ) * (M.pw c σ p - β) = (p.1.1 - β) +
      ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) + M.r s * β - c s p) := by
  have hR := (M.continuous_R.neg.rexp).continuousOn (s := uIcc 0 σ)
  have hy := M.intervalIntegrable_ey p.1.2 p.2 0 σ
  have hc : IntervalIntegrable (fun s => exp (-M.R s) * c s p) volume 0 σ :=
    hI.continuousOn_mul hR
  have hr : IntervalIntegrable (fun s => M.r s * exp (-M.R s)) volume 0 σ :=
    (M.intervalIntegrable_r 0 σ).mul_continuousOn hR
  have hdefl := exp_neg_integral_eq M.hr_meas M.abs_r_le σ
  have hRdef : ∀ t, M.R t = ∫ s in (0:ℝ)..t, M.r s := fun t => rfl
  simp only [← hRdef] at hdefl
  have e1 : exp (-M.R σ) * M.pw c σ p = p.1.1 +
      ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) := by
    rw [M.pw_eq, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have e2 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) + M.r s * β - c s p) =
      (∫ s in (0:ℝ)..σ, exp (-M.R s) * M.y (state p.1.2 s p.2)) +
        β * (∫ s in (0:ℝ)..σ, M.r s * exp (-M.R s)) -
          ∫ s in (0:ℝ)..σ, exp (-M.R s) * c s p := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hy (hr.const_mul β),
      ← intervalIntegral.integral_sub (hy.add (hr.const_mul β)) hc]
    congr 1; funext s; ring
  have e3 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) =
      (∫ s in (0:ℝ)..σ, exp (-M.R s) * M.y (state p.1.2 s p.2)) -
        ∫ s in (0:ℝ)..σ, exp (-M.R s) * c s p := by
    rw [← intervalIntegral.integral_sub hy hc]; congr 1; funext s; ring
  rw [mul_sub, e1, e2, e3, hdefl]
  ring

section Bounds

variable {M}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {β η K2 : ℝ}

lemma indE_nonneg (τ : ℝ) (p : IState × Path) : 0 ≤ E.indicator (fun _ => (1:ℝ)) (τ, p) :=
  indicator_nonneg (fun _ _ => zero_le_one) _

lemma indE_le (τ : ℝ) (p : IState × Path) : E.indicator (fun _ => (1:ℝ)) (τ, p) ≤ 1 := by
  by_cases h : (τ, p) ∈ E
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; exact zero_le_one

lemma indE_eq_zero (hE : M.LowSet c β η K2 E) {τ : ℝ} (hτ : τ ∉ Icc 0 M.T)
    (p : IState × Path) : E.indicator (fun _ => (1:ℝ)) (τ, p) = 0 := by
  rw [indicator_of_notMem]
  intro hq; exact hτ (hE.dates _ hq)

lemma measurable_indE (hE : M.LowSet c β η K2 E) :
    Measurable (Function.uncurry fun (τ : ℝ) (p : IState × Path) =>
      E.indicator (fun _ => (1:ℝ)) (τ, p)) := by
  have e : (Function.uncurry fun (τ : ℝ) (p : IState × Path) =>
      E.indicator (fun _ => (1:ℝ)) (τ, p)) = E.indicator (fun _ => (1:ℝ)) := by
    funext q; rfl
  rw [e]; exact measurable_const.indicator hE.meas

lemma intervalIntegrable_indE (hE : M.LowSet c β η K2 E) (p : IState × Path) (u w : ℝ) :
    IntervalIntegrable (fun τ => E.indicator (fun _ => (1:ℝ)) (τ, p)) volume u w := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun
    ((measurable_indE hE).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (ae_of_all _ fun τ => ?_)
  show ‖E.indicator (fun _ => (1:ℝ)) (τ, p)‖ ≤ ‖(1:ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (indE_nonneg τ p), abs_one]
  exact indE_le τ p

lemma lwI_nonneg (hE : M.LowSet c β η K2 E) (s : ℝ) (p : IState × Path) : 0 ≤ lwI E s p := by
  unfold lwI
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun τ _ => indE_nonneg τ p
  · rw [intervalIntegral.integral_of_ge hs, integral_Ioc_eq_integral_Ioo]
    have : ∫ τ in Ioo s 0, E.indicator (fun _ => (1:ℝ)) (τ, p) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ =>
        indE_eq_zero hE (fun h => absurd h.1 (not_le.mpr hτ.2)) p
    rw [this, neg_zero]

lemma lwI_le (hE : M.LowSet c β η K2 E) (s : ℝ) (p : IState × Path) : lwI E s p ≤ M.T := by
  unfold lwI
  rcases le_total s 0 with hs | hs
  · rw [intervalIntegral.integral_of_ge hs]
    have : 0 ≤ ∫ τ in Ioc s 0, E.indicator (fun _ => (1:ℝ)) (τ, p) :=
      setIntegral_nonneg measurableSet_Ioc fun τ _ => indE_nonneg τ p
    linarith [M.hT]
  · have hI := intervalIntegrable_indE hE p
    calc ∫ τ in (0:ℝ)..s, E.indicator (fun _ => (1:ℝ)) (τ, p)
        ≤ ∫ τ in (0:ℝ)..(max s M.T), E.indicator (fun _ => (1:ℝ)) (τ, p) :=
          intervalIntegral.integral_mono_interval le_rfl hs (le_max_left _ _)
            (ae_of_all _ fun τ => indE_nonneg τ p) (hI 0 (max s M.T))
      _ = ∫ τ in (0:ℝ)..M.T, E.indicator (fun _ => (1:ℝ)) (τ, p) := by
          rcases le_total s M.T with h | h
          · rw [max_eq_right h]
          · rw [max_eq_left h, ← intervalIntegral.integral_add_adjacent_intervals (hI 0 M.T)
              (hI M.T s)]
            have : ∫ τ in M.T..s, E.indicator (fun _ => (1:ℝ)) (τ, p) = 0 := by
              rw [intervalIntegral.integral_of_le h]
              refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
              exact indE_eq_zero hE (fun h' => absurd h'.2 (not_le.mpr hτ.1)) p
            rw [this, add_zero]
      _ ≤ ∫ _τ in (0:ℝ)..M.T, (1:ℝ) :=
          intervalIntegral.integral_mono_on M.hT.le (hI 0 M.T) intervalIntegrable_const
            fun τ _ => indE_le τ p
      _ = M.T := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]

lemma continuous_lwI (hE : M.LowSet c β η K2 E) (p : IState × Path) :
    Continuous fun s => lwI E s p := by
  unfold lwI
  exact intervalIntegral.continuous_primitive (intervalIntegrable_indE hE p) 0

lemma measurable_lwI (hE : M.LowSet c β η K2 E) :
    Measurable (Function.uncurry (lwI E)) :=
  measurable_intervalIntegral_param' (measurable_indE hE)

lemma lwI_adapted (hE : M.LowSet c β η K2 E) {σ : ℝ} (hσ : 0 ≤ σ) (x : IState) {ω ω' : Path}
    (hn : Nice ω) (hn' : Nice ω') (hs : SameHist σ ω ω') :
    lwI E σ (x, ω) = lwI E σ (x, ω') := by
  unfold lwI
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ] at hτ
  have hs' := sameHist_mono hs hτ.2
  by_cases hq : (τ, (x, ω)) ∈ E
  · have hq' := (hE.adapted τ hτ.1 x ω ω' hn hn' hs').mp hq
    simp only [indicator_of_mem hq, indicator_of_mem hq']
  · have hq' : (τ, (x, ω')) ∉ E := fun h => hq ((hE.adapted τ hτ.1 x ω ω' hn hn' hs').mpr h)
    simp only [indicator_of_notMem hq, indicator_of_notMem hq']

lemma lwB_nonneg (hE : M.LowSet c β η K2 E) (s : ℝ) (p : IState × Path) :
    0 ≤ M.lwB E c β s p := by
  unfold lwB
  refine indicator_nonneg (fun q hq => ?_) _
  linarith [(hE.wealth q hq).1, hE.pos]

lemma lwB_le (hE : M.LowSet c β η K2 E) (s : ℝ) (p : IState × Path) :
    M.lwB E c β s p ≤ K2 := by
  unfold lwB
  by_cases hq : (s, p) ∈ E
  · rw [indicator_of_mem hq]; exact (hE.wealth _ hq).2
  · rw [indicator_of_notMem hq]; exact le_trans hE.pos.le hE.le

lemma measurable_lwB (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) :
    Measurable (Function.uncurry (M.lwB E c β)) := by
  have e : Function.uncurry (M.lwB E c β) = E.indicator fun q => M.pw c q.1 q.2 - β := by
    funext q; rfl
  rw [e]
  exact ((M.measurable_pw_joint hc.meas).sub measurable_const).indicator hE.meas

lemma lwB_adapted (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) {σ : ℝ} (hσ : 0 ≤ σ) (x : IState)
    {ω ω' : Path} (hn : Nice ω) (hn' : Nice ω') (hs : SameHist σ ω ω') :
    M.lwB E c β σ (x, ω) = M.lwB E c β σ (x, ω') := by
  unfold lwB
  by_cases hq : (σ, (x, ω)) ∈ E
  · have hq' := (hE.adapted σ hσ x ω ω' hn hn' hs).mp hq
    rw [indicator_of_mem hq, indicator_of_mem hq']
    simp only
    rw [M.pw_adapted hc hσ x hn hn' hs]
  · have hq' : (σ, (x, ω')) ∉ E := fun h => hq ((hE.adapted σ hσ x ω ω' hn hn' hs).mpr h)
    rw [indicator_of_notMem hq, indicator_of_notMem hq']

lemma lwDev_ge (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) {ε : ℝ} (hε0 : 0 ≤ ε) (s : ℝ)
    (p : IState × Path) : (1 - ε * M.T) * c s p ≤ M.lwDev E c β ε s p := by
  unfold lwDev
  have h1 : ε * lwI E s p ≤ ε * M.T := mul_le_mul_of_nonneg_left (lwI_le hE s p) hε0
  have h2 := mul_nonneg hε0 (lwB_nonneg hE s p)
  nlinarith [hc.nonneg s p]

lemma lwDev_le (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (s : ℝ) (p : IState × Path) : M.lwDev E c β ε s p ≤ c s p + K2 := by
  unfold lwDev
  have h1 := mul_nonneg hε0 (lwI_nonneg hE s p)
  have h2 : ε * M.lwB E c β s p ≤ K2 := by
    calc ε * M.lwB E c β s p ≤ 1 * M.lwB E c β s p :=
          mul_le_mul_of_nonneg_right hε1 (lwB_nonneg hE s p)
      _ ≤ K2 := by rw [one_mul]; exact lwB_le hE s p
  nlinarith [hc.nonneg s p]

/-- **The scaling deviation is a plan.** -/
theorem isPPlan_lwDev (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεT : ε * M.T ≤ 1) : IsPPlan (M.lwDev E c β ε) where
  meas := by
    have e : Function.uncurry (M.lwDev E c β ε) = fun q =>
        (1 - ε * Function.uncurry (lwI E) q) * c q.1 q.2 +
          ε * Function.uncurry (M.lwB E c β) q := by
      funext q; rfl
    rw [e]
    exact ((measurable_const.sub ((measurable_lwI hE).const_mul ε)).mul hc.meas).add
      ((measurable_lwB hE hc).const_mul ε)
  nonneg := fun s p =>
    le_trans (mul_nonneg (by linarith) (hc.nonneg s p)) (lwDev_ge hE hc hε0 s p)
  adapted := by
    intro σ hσ x ω ω' hn hn' hs
    unfold lwDev
    rw [hc.adapted σ hσ x ω ω' hn hn' hs, lwI_adapted hE hσ x hn hn' hs,
      lwB_adapted hE hc hσ x hn hn' hs]

lemma intervalIntegrable_lwB (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) (p : IState × Path)
    (u w : ℝ) : IntervalIntegrable (fun s => M.lwB E c β s p) volume u w := by
  refine (intervalIntegrable_const (c := K2)).mono_fun ((measurable_lwB hE hc).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  show ‖M.lwB E c β s p‖ ≤ ‖K2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (lwB_nonneg hE s p),
    abs_of_nonneg (le_trans hE.pos.le hE.le)]
  exact lwB_le hE s p

lemma intervalIntegrable_lwDev (hE : M.LowSet c β η K2 E) {ε σ : ℝ} {p : IState × Path}
    (hcI : IntervalIntegrable (fun s => c s p) volume 0 σ) (hc : IsPPlan c) :
    IntervalIntegrable (fun s => M.lwDev E c β ε s p) volume 0 σ := by
  have e : (fun s => M.lwDev E c β ε s p) = fun s =>
      (1 - ε * lwI E s p) * c s p + ε * M.lwB E c β s p := rfl
  rw [e]
  exact (hcI.continuousOn_mul ((continuous_const.sub
    ((continuous_lwI hE p).const_smul ε)).continuousOn)).add
    ((intervalIntegrable_lwB hE hc p 0 σ).const_mul ε)

/-- **Scaling preserves feasibility**: `a_ε - β ≥ (1 - ε I) (a - β)` when income above the base
is nonnegative. -/
theorem pw_lwDev_ge (hE : M.LowSet c β η K2 E) (hc : IsPPlan c)
    (hz : ∀ s j, 0 ≤ M.y j + M.r s * β) {ε σ : ℝ} (hε0 : 0 ≤ ε) (hσ : 0 ≤ σ)
    {p : IState × Path} (hcI : IntervalIntegrable (fun s => c s p) volume 0 σ) :
    (1 - ε * lwI E σ p) * (M.pw c σ p - β) ≤ M.pw (M.lwDev E c β ε) σ p - β := by
  have hR := (M.continuous_R.neg.rexp).continuousOn (s := uIcc 0 σ)
  have hdevI := intervalIntegrable_lwDev hE (ε := ε) hcI hc (β := β)
  have hb1 := M.pw_base c p β σ hcI
  have hb2 := M.pw_base (M.lwDev E c β ε) p β σ hdevI
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun s =>
      exp (-M.R s) * (M.y (state p.1.2 s p.2) + M.r s * β - c s p) := ⟨_, rfl⟩
  have hy := M.intervalIntegrable_ey p.1.2 p.2 0 σ
  have hr : IntervalIntegrable (fun s => M.r s * exp (-M.R s)) volume 0 σ :=
    (M.intervalIntegrable_r 0 σ).mul_continuousOn hR
  have hcR : IntervalIntegrable (fun s => exp (-M.R s) * c s p) volume 0 σ :=
    hcI.continuousOn_mul hR
  have hwI : ∀ σ', σ' ∈ Icc 0 σ → IntervalIntegrable w volume 0 σ' := by
    intro σ' hσ'
    have hmono : uIcc 0 σ' ⊆ uIcc 0 σ := by
      rw [uIcc_of_le hσ'.1, uIcc_of_le hσ]; exact Icc_subset_Icc le_rfl hσ'.2
    have h1 := (hy.add (hr.const_mul β)).sub hcR
    refine (h1.mono_set hmono).congr (fun s _ => ?_)
    rw [hw]; ring
  have hiEI := intervalIntegrable_indE hE p 0 σ
  have hIc : Continuous fun s => lwI E s p := continuous_lwI hE p
  have hw0 : IntervalIntegrable w volume 0 σ := hwI σ ⟨hσ, le_rfl⟩
  have hWc : ContinuousOn (fun s => ∫ u in (0:ℝ)..s, w u) (uIcc 0 σ) := by
    have h := (intervalIntegrable_iff_integrableOn_Icc_of_le hσ).mp hw0
    rw [← uIcc_of_le hσ] at h
    exact intervalIntegral.continuousOn_primitive_interval h
  have hprod := integral_product_rule hiEI hw0
  have hIdef : ∀ s, lwI E s p = ∫ u in (0:ℝ)..s, E.indicator (fun _ => (1:ℝ)) (u, p) :=
    fun s => rfl
  simp only [← hIdef] at hprod
  -- integrability of the pieces
  have h1 : IntervalIntegrable (fun x => E.indicator (fun _ => (1:ℝ)) (x, p) *
      ∫ u in (0:ℝ)..x, w u) volume 0 σ :=
    hiEI.mul_continuousOn hWc
  have h2 : IntervalIntegrable (fun x => lwI E x p * w x) volume 0 σ :=
    hw0.continuousOn_mul hIc.continuousOn
  have h3 : IntervalIntegrable (fun x => lwI E x p * (exp (-M.R x) * c x p)) volume 0 σ :=
    hcR.continuousOn_mul hIc.continuousOn
  have h4 : IntervalIntegrable (fun x => exp (-M.R x) * M.lwB E c β x p) volume 0 σ :=
    (intervalIntegrable_lwB hE hc p 0 σ).continuousOn_mul hR
  have h5 : IntervalIntegrable (fun x => E.indicator (fun _ => (1:ℝ)) (x, p) * (p.1.1 - β))
      volume 0 σ :=
    hiEI.mul_const _
  -- the integral in the wealth of the deviation
  have e_dev : ∫ s in (0:ℝ)..σ, exp (-M.R s) *
      (M.y (state p.1.2 s p.2) + M.r s * β - M.lwDev E c β ε s p) =
      (∫ s in (0:ℝ)..σ, w s) + ε * (∫ s in (0:ℝ)..σ, lwI E s p * (exp (-M.R s) * c s p)) -
        ε * ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.lwB E c β s p := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hw0 (h3.const_mul ε),
      ← intervalIntegral.integral_sub (hw0.add (h3.const_mul ε)) (h4.const_mul ε)]
    congr 1; funext s; rw [hw]; unfold lwDev; ring
  -- on `E`, `1_E (a₀ - β + ∫₀ˣ w) = e^{-R} (a - β)`
  have e_pt : ∀ x ∈ uIcc 0 σ, E.indicator (fun _ => (1:ℝ)) (x, p) * (∫ u in (0:ℝ)..x, w u) + E.indicator (fun _ => (1:ℝ)) (x, p) * (p.1.1 - β) =
      exp (-M.R x) * M.lwB E c β x p := by
    intro x hx
    rw [uIcc_of_le hσ] at hx
    unfold lwB
    by_cases hq : (x, p) ∈ E
    · simp only [indicator_of_mem hq, one_mul]
      have hcx : IntervalIntegrable (fun s => c s p) volume 0 x := by
        refine hcI.mono_set ?_
        rw [uIcc_of_le hx.1, uIcc_of_le hσ]; exact Icc_subset_Icc le_rfl hx.2
      rw [M.pw_base c p β x hcx, hw]; ring
    · simp only [indicator_of_notMem hq]; ring
  have e_sum : (∫ x in (0:ℝ)..σ, E.indicator (fun _ => (1:ℝ)) (x, p) * ∫ u in (0:ℝ)..x, w u) +
      (∫ x in (0:ℝ)..σ, E.indicator (fun _ => (1:ℝ)) (x, p) * (p.1.1 - β)) =
      ∫ x in (0:ℝ)..σ, exp (-M.R x) * M.lwB E c β x p := by
    rw [← intervalIntegral.integral_add h1 h5]
    exact intervalIntegral.integral_congr e_pt
  have e_A : ∫ x in (0:ℝ)..σ, E.indicator (fun _ => (1:ℝ)) (x, p) * (p.1.1 - β) = lwI E σ p * (p.1.1 - β) := by
    rw [intervalIntegral.integral_mul_const, hIdef]
  have e_split : ∫ x in (0:ℝ)..σ, (E.indicator (fun _ => (1:ℝ)) (x, p) * (∫ u in (0:ℝ)..x, w u) + lwI E x p * w x) =
      (∫ x in (0:ℝ)..σ, E.indicator (fun _ => (1:ℝ)) (x, p) * ∫ u in (0:ℝ)..x, w u) + ∫ x in (0:ℝ)..σ, lwI E x p * w x :=
    intervalIntegral.integral_add h1 h2
  have e_z : (∫ x in (0:ℝ)..σ, lwI E x p * w x) +
      (∫ x in (0:ℝ)..σ, lwI E x p * (exp (-M.R x) * c x p)) =
      ∫ x in (0:ℝ)..σ, lwI E x p * (exp (-M.R x) * (M.y (state p.1.2 x p.2) + M.r x * β)) := by
    rw [← intervalIntegral.integral_add h2 h3]
    congr 1; funext x; rw [hw]; ring
  have hzpos : 0 ≤ ∫ x in (0:ℝ)..σ, lwI E x p *
      (exp (-M.R x) * (M.y (state p.1.2 x p.2) + M.r x * β)) :=
    intervalIntegral.integral_nonneg hσ fun x _ =>
      mul_nonneg (lwI_nonneg hE x p) (mul_nonneg (exp_pos _).le (hz x _))
  -- assemble
  have hwdef : (fun s => exp (-M.R s) * (M.y (state p.1.2 s p.2) + M.r s * β - c s p)) = w := by
    rw [hw]
  rw [hwdef] at hb1
  rw [e_dev] at hb2
  have hkey : exp (-M.R σ) * (M.pw (M.lwDev E c β ε) σ p - β) -
      (1 - ε * lwI E σ p) * (exp (-M.R σ) * (M.pw c σ p - β)) =
      ε * ∫ x in (0:ℝ)..σ, lwI E x p *
        (exp (-M.R x) * (M.y (state p.1.2 x p.2) + M.r x * β)) := by
    have hP : lwI E σ p * (∫ s in (0:ℝ)..σ, w s) =
        (∫ x in (0:ℝ)..σ, E.indicator (fun _ => (1:ℝ)) (x, p) * ∫ u in (0:ℝ)..x, w u) +
          ∫ x in (0:ℝ)..σ, lwI E x p * w x := by
      rw [← e_split, ← hprod]
    linear_combination hb2 - (1 - ε * lwI E σ p) * hb1 + ε * hP + ε * e_sum - ε * e_A + ε * e_z
  have hexp := exp_pos (-M.R σ)
  have hfin : (1 - ε * lwI E σ p) * (exp (-M.R σ) * (M.pw c σ p - β)) ≤
      exp (-M.R σ) * (M.pw (M.lwDev E c β ε) σ p - β) := by
    nlinarith [mul_nonneg hε0 hzpos]
  have : exp (-M.R σ) * ((1 - ε * lwI E σ p) * (M.pw c σ p - β)) ≤
      exp (-M.R σ) * (M.pw (M.lwDev E c β ε) σ p - β) := by linarith [hfin]
  exact le_of_mul_le_mul_left this hexp

/-- **The scaling deviation keeps wealth above the limit.** -/
theorem pfeasI_lwDev (hE : M.LowSet c β η K2 E) (hc : IsPPlan c)
    (hz : ∀ s j, 0 ≤ M.y j + M.r s * β) (hβ : M.abar ≤ β) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεT : ε * M.T ≤ 1) {ν : Measure IState} (hf : M.PFeasI ν c) :
    M.PFeasI ν (M.lwDev E c β ε) := by
  filter_upwards [hf] with p hp σ hσ
  obtain ⟨hI, hw⟩ := hp σ hσ
  refine ⟨intervalIntegrable_lwDev hE hI hc, ?_⟩
  have h := pw_lwDev_ge hE hc hz hε0 hσ hI
  have hk0 : 0 ≤ 1 - ε * lwI E σ p := by
    have := mul_le_mul_of_nonneg_left (lwI_le hE σ p) hε0; linarith
  have hk1 : 1 - ε * lwI E σ p ≤ 1 := by
    have := mul_nonneg hε0 (lwI_nonneg hE σ p); linarith
  nlinarith [mul_le_mul_of_nonneg_left hw hk0, mul_le_mul_of_nonneg_left hβ (by linarith : 0 ≤ 1 - (1 - ε * lwI E σ p))]

end Bounds

/-! ### Concavity bound and payoff -/

/-- `u((1-εI)x + εd) - u(x) ≥ ε ((…)^{-γ} d - (1-εT')^{-γ} I x^{1-γ})` for `0 ≤ I ≤ T'`. -/
lemma util_scale_ge {γ x d ε I T' : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hε : 0 < ε)
    (hI0 : 0 ≤ I) (hIT : I ≤ T') (hεT : ε * T' < 1) (hpos : 1 ≤ γ → 0 < x) :
    ε * (((1 - ε * I) * x + ε * d) ^ (-γ) * d - (1 - ε * T') ^ (-γ) * (I * x ^ (1 - γ))) ≤
      util γ ((1 - ε * I) * x + ε * d) - util γ x := by
  have hk0 : 0 < 1 - ε * I := by nlinarith [mul_le_mul_of_nonneg_left hIT hε.le]
  have hkT : 1 - ε * T' ≤ 1 - ε * I := by nlinarith [mul_le_mul_of_nonneg_left hIT hε.le]
  have hkT0 : 0 < 1 - ε * T' := by linarith
  have h1 := util_add_ge hγ (mul_nonneg hk0.le hx) hd hε (fun h => mul_pos hk0 (hpos h))
  -- `u(kx) - u(x) ≥ -ε I k^{-γ} x^{1-γ}`
  have h2 : -(ε * ((1 - ε * T') ^ (-γ) * (I * x ^ (1 - γ)))) ≤
      util γ ((1 - ε * I) * x) - util γ x := by
    rcases eq_or_lt_of_le hx with h0 | h0
    · subst h0
      have hγ1 : ¬ 1 ≤ γ := fun h => absurd (hpos h) (lt_irrefl 0)
      push Not at hγ1
      rw [mul_zero, Real.zero_rpow (by linarith), mul_zero, mul_zero, mul_zero, neg_zero,
        sub_self]
    · have ht := util_le_tangent hγ (mul_pos hk0 h0) h0.le (fun _ => h0)
      have e : ((1 - ε * I) * x) ^ (-γ) * (x - (1 - ε * I) * x) =
          ε * ((1 - ε * I) ^ (-γ) * (I * x ^ (1 - γ))) := by
        rw [Real.mul_rpow hk0.le h0.le, ← rpow_neg_mul_self h0]; ring
      have hle : (1 - ε * I) ^ (-γ) ≤ (1 - ε * T') ^ (-γ) :=
        Real.rpow_le_rpow_of_nonpos hkT0 hkT (by linarith)
      have hnn : 0 ≤ I * x ^ (1 - γ) := mul_nonneg hI0 (Real.rpow_nonneg h0.le _)
      have := mul_le_mul_of_nonneg_right hle hnn
      nlinarith [mul_le_mul_of_nonneg_left this hε.le]
  linarith

section FOC

variable {M}
variable {E : Set (ℝ × (IState × Path))} {c : ℝ → IState × Path → ℝ} {β η K2 : ℝ}

/-- The cost of the scaling: `E ∫ e^{-ρs} I(s) c(s)^{1-γ} ds`. -/
noncomputable def LI (M : Model) (ν : Measure IState) (E : Set (ℝ × (IState × Path)))
    (c : ℝ → IState × Path → ℝ) : ℝ :=
  ∫ q, exp (-(M.ρ * q.1)) * (lwI E q.1 q.2 * c q.1 q.2 ^ (1 - M.γ)) ∂(M.pmeasI ν)

lemma integrable_rho_rpow {ν : Measure IState} [IsProbabilityMeasure ν] (hc : IsPPlan c)
    (hi : Integrable (M.prun c) (M.pmeasI ν)) :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (1 - M.γ))
      (M.pmeasI ν) := by
  by_cases hγ : M.γ = 1
  · refine (M.integrable_exp_pmeasI (ν := ν)).congr (ae_of_all _ fun q => ?_)
    simp only [hγ, sub_self, Real.rpow_zero, mul_one]
  · refine (hi.const_mul (1 - M.γ)).congr (ae_of_all _ fun q => ?_)
    simp only [prun]
    rw [← one_sub_mul_util hγ]; ring

lemma integrable_LI (hE : M.LowSet c β η K2 E) {ν : Measure IState} [IsProbabilityMeasure ν]
    (hc : IsPPlan c) (hi : Integrable (M.prun c) (M.pmeasI ν)) :
    Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (lwI E q.1 q.2 * c q.1 q.2 ^ (1 - M.γ))) (M.pmeasI ν) := by
  refine Integrable.mono' ((integrable_rho_rpow hc hi).norm.const_mul M.T)
    ((measurable_fst.const_mul M.ρ).neg.exp.mul
      ((measurable_lwI hE).mul (hc.meas.pow_const _))).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  have hI0 := lwI_nonneg hE q.1 q.2
  have hIT := lwI_le hE q.1 q.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hI0,
    abs_mul (exp _)]
  have h0 := abs_nonneg (c q.1 q.2 ^ (1 - M.γ))
  have he := abs_nonneg (exp (-(M.ρ * q.1)))
  nlinarith [mul_le_mul_of_nonneg_right hIT (mul_nonneg he h0)]

/-- **The first order condition of the scaling deviation**, for a fixed `ε`:
`E ∫ e^{-ρs} c_ε^{-γ} 1_E b ≤ (1 - εT)^{-γ} E ∫ e^{-ρs} I c^{1-γ}`. -/
theorem foc_lwDev (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) (hz : ∀ s j, 0 ≤ M.y j + M.r s * β)
    (hβ : M.abar ≤ β) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hεT : ε * M.T ≤ 1 / 2) :
    Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
        (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2)) (M.pmeasI ν) ∧
      ∫ q, exp (-(M.ρ * q.1)) * (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2)
        ∂(M.pmeasI ν) ≤ (1 - ε * M.T) ^ (-M.γ) * M.LI ν E c := by
  obtain ⟨hp, hi⟩ := M.JI_ne_bot hJb
  have hεT1 : ε * M.T < 1 := by linarith
  have hP := isPPlan_lwDev hE hc hε0.le hεT1.le (β := β)
  have hF := pfeasI_lwDev hE hc hz hβ hε0.le hεT1.le hf
  have hposq : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < c q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · filter_upwards [hp hγ] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  have hPos : M.PPos (M.pmeasI ν) (M.lwDev E c β ε) := by
    intro hγ
    filter_upwards [hp hγ] with q hq
    exact lt_of_lt_of_le (mul_pos (by linarith) hq) (lwDev_ge hE hc hε0.le q.1 q.2)
  -- integrability of the payoff
  have hLo := integrable_util_scale hc hp hi (ε := ε * M.T) hεT1
  have hUp : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      (hstar M.γ 1 + K2 + c q.1 q.2)) (M.pmeasI ν) := by
    have h1 := M.integrable_exp_pmeasI (ν := ν)
    have h2 := (M.discCons htail hsupp hc hf).1
    refine ((h1.const_mul (hstar M.γ 1 + K2)).add h2).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.add_apply]; ring
  have hiE : Integrable (M.prun (M.lwDev E c β ε)) (M.pmeasI ν) := by
    refine Integrable.mono' (hLo.abs.add hUp.abs) (M.measurable_prun hP.meas).aestronglyMeasurable ?_
    filter_upwards [hposq] with q hq
    have he := exp_pos (-(M.ρ * q.1))
    have hge := lwDev_ge hE hc hε0.le (β := β) q.1 q.2
    have hle := lwDev_le hE hc hε0.le (by linarith) (β := β) q.1 q.2
    have hdev0 : 0 ≤ M.lwDev E c β ε q.1 q.2 := hP.nonneg _ _
    have hlo : util M.γ ((1 - ε * M.T) * c q.1 q.2) ≤ util M.γ (M.lwDev E c β ε q.1 q.2) := by
      rcases eq_or_lt_of_le (hc.nonneg q.1 q.2) with h0 | h0
      · have hγ : M.γ < 1 := by
          by_contra h; push Not at h; exact absurd (hq h) (by rw [← h0]; exact lt_irrefl 0)
        rw [← h0, mul_zero, util_zero_of_lt_one hγ, util_ne_one hγ.ne]
        exact div_nonneg (Real.rpow_nonneg hdev0 _) (by linarith)
      · exact util_mono M.hγ (mul_pos (by linarith) h0) hge
    have hup : util M.γ (M.lwDev E c β ε q.1 q.2) ≤ hstar M.γ 1 + K2 + c q.1 q.2 := by
      have := util_sub_le_hstar M.hγ one_pos hdev0
        (fun h => lt_of_lt_of_le (mul_pos (by linarith) (hq h)) hge)
      linarith
    have h1 : exp (-(M.ρ * q.1)) * util M.γ ((1 - ε * M.T) * c q.1 q.2) ≤
        M.prun (M.lwDev E c β ε) q := mul_le_mul_of_nonneg_left hlo he.le
    have h2 : M.prun (M.lwDev E c β ε) q ≤
        exp (-(M.ρ * q.1)) * (hstar M.γ 1 + K2 + c q.1 q.2) := mul_le_mul_of_nonneg_left hup he.le
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    exact le_trans (abs_le_max_abs_abs h1 h2) (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
  have hopt' := integral_prun_le_of_opt hJb hopt hP hF hPos hiE
  -- the pointwise bound
  have hLIi := integrable_LI hE hc hi (ν := ν)
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℝ × (IState × Path) → ℝ, Bf = fun q =>
      (1 - ε * M.T) ^ (-M.γ) * (exp (-(M.ρ * q.1)) * (lwI E q.1 q.2 * c q.1 q.2 ^ (1 - M.γ))) :=
    ⟨_, rfl⟩
  have hBi : Integrable Bf (M.pmeasI ν) := by rw [hBf]; exact hLIi.const_mul _
  have hAm : Measurable fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2) :=
    (measurable_fst.const_mul M.ρ).neg.exp.mul ((hP.meas.pow_const _).mul (measurable_lwB hE hc))
  have hpt : ∀ᵐ q ∂(M.pmeasI ν), exp (-(M.ρ * q.1)) *
      (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2) ≤
        (M.prun (M.lwDev E c β ε) q - M.prun c q) / ε + Bf q := by
    filter_upwards [hposq] with q hq
    have he := exp_pos (-(M.ρ * q.1))
    have key := util_scale_ge M.hγ (hc.nonneg q.1 q.2) (lwB_nonneg hE q.1 q.2) hε0
      (lwI_nonneg hE q.1 q.2) (lwI_le hE q.1 q.2) hεT1 hq
    have h := mul_le_mul_of_nonneg_left key he.le
    rw [hBf]
    simp only [prun]
    unfold lwDev
    rw [← sub_le_iff_le_add, le_div_iff₀ hε0]
    linarith
  have hA0 : ∀ q : ℝ × (IState × Path), 0 ≤ exp (-(M.ρ * q.1)) *
      (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2) := fun q =>
    mul_nonneg (exp_pos _).le (mul_nonneg (Real.rpow_nonneg (hP.nonneg _ _) _)
      (lwB_nonneg hE _ _))
  have hdiffI : Integrable (fun q => (M.prun (M.lwDev E c β ε) q - M.prun c q) / ε)
      (M.pmeasI ν) := (hiE.sub hi).div_const ε
  have hboundI : Integrable (fun q => (M.prun (M.lwDev E c β ε) q - M.prun c q) / ε + Bf q)
      (M.pmeasI ν) := hdiffI.add hBi
  have hAi : Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2)) (M.pmeasI ν) := by
    refine Integrable.mono' hboundI hAm.aestronglyMeasurable ?_
    filter_upwards [hpt] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hA0 q)]; exact hq
  refine ⟨hAi, ?_⟩
  calc ∫ q, exp (-(M.ρ * q.1)) * (M.lwDev E c β ε q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2)
        ∂(M.pmeasI ν) ≤ ∫ q, ((M.prun (M.lwDev E c β ε) q - M.prun c q) / ε + Bf q)
          ∂(M.pmeasI ν) := integral_mono_ae hAi hboundI hpt
    _ = (∫ q, M.prun (M.lwDev E c β ε) q ∂(M.pmeasI ν) - ∫ q, M.prun c q ∂(M.pmeasI ν)) / ε +
          ∫ q, Bf q ∂(M.pmeasI ν) := by
        rw [integral_add hdiffI hBi, integral_div, integral_sub hiE hi]
    _ ≤ 0 / ε + ∫ q, Bf q ∂(M.pmeasI ν) := by
        gcongr; linarith
    _ = (1 - ε * M.T) ^ (-M.γ) * M.LI ν E c := by
        rw [zero_div, zero_add, hBf, integral_const_mul]; rfl

/-- **The first order condition of the scaling deviation in the limit `ε → 0`**:
`E ∫ e^{-ρs} 1_E b u'(c) ≤ E ∫ e^{-ρs} I c^{1-γ}`, with `u'(0) = ∞`. -/
theorem foc_lwDev_lim (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hE : M.LowSet c β η K2 E) (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) (hz : ∀ s j, 0 ≤ M.y j + M.r s * β)
    (hβ : M.abar ≤ β) :
    ∫⁻ q, ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2) * muE M.γ (c q.1 q.2)
      ∂(M.pmeasI ν) ≤ ENNReal.ofReal (M.LI ν E c) := by
  have hT1 : 0 < M.T + 1 := by linarith [M.hT]
  obtain ⟨εn, hεn⟩ : ∃ εn : ℕ → ℝ, εn = fun n : ℕ => 1 / (2 * (M.T + 1) * ((n : ℝ) + 1)) :=
    ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < εn n := fun n => by rw [hεn]; positivity
  have hε1 : ∀ n, εn n ≤ 1 / 2 := fun n => by
    rw [hεn]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [M.hT, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hεT : ∀ n, εn n * M.T ≤ 1 / 2 := fun n => by
    rw [hεn, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [M.hT, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hεlim : Tendsto εn atTop (𝓝 0) := by
    rw [hεn]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 * (M.T + 1))
    rw [zero_div] at h
    refine h.congr fun n => ?_
    field_simp
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ × (IState × Path) → ℝ, A = fun n q =>
      exp (-(M.ρ * q.1)) * (M.lwDev E c β (εn n) q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2) :=
    ⟨_, rfl⟩
  have hfoc := fun n => foc_lwDev htail hsupp hE hc hf hJb hopt hz hβ (hε0 n) (hε1 n) (hεT n)
  have hP : ∀ n, IsPPlan (M.lwDev E c β (εn n)) := fun n =>
    isPPlan_lwDev hE hc (hε0 n).le (by linarith [hεT n])
  have hA0 : ∀ n q, 0 ≤ A n q := fun n q => by
    rw [hA]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (Real.rpow_nonneg ((hP n).nonneg _ _) _)
      (lwB_nonneg hE _ _))
  have hAm : ∀ n, Measurable (A n) := fun n => by
    rw [hA]
    exact (measurable_fst.const_mul M.ρ).neg.exp.mul
      (((hP n).meas.pow_const _).mul (measurable_lwB hE hc))
  have hbound : ∀ n, ∫⁻ q, ENNReal.ofReal (A n q) ∂(M.pmeasI ν) ≤
      ENNReal.ofReal ((1 - εn n * M.T) ^ (-M.γ) * M.LI ν E c) := by
    intro n
    obtain ⟨hi, hle⟩ := hfoc n
    rw [← ofReal_integral_eq_lintegral_ofReal (by rw [hA]; exact hi)
      (ae_of_all _ fun q => hA0 n q)]
    exact ENNReal.ofReal_le_ofReal (by rw [hA]; exact hle)
  have hlimB : Tendsto (fun n => ENNReal.ofReal ((1 - εn n * M.T) ^ (-M.γ) * M.LI ν E c))
      atTop (𝓝 (ENNReal.ofReal (M.LI ν E c))) := by
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n => (1 - εn n * M.T) ^ (-M.γ)) atTop (𝓝 ((1 - 0 * M.T) ^ (-M.γ))) :=
      (tendsto_const_nhds.sub (hεlim.mul_const M.T)).rpow_const (Or.inl (by norm_num))
    rw [zero_mul, sub_zero, Real.one_rpow] at h1
    simpa using h1.mul_const (M.LI ν E c)
  have hfatou : ∫⁻ q, liminf (fun n => ENNReal.ofReal (A n q)) atTop ∂(M.pmeasI ν) ≤
      ENNReal.ofReal (M.LI ν E c) := by
    refine le_trans (lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hAm n))) ?_
    rw [← hlimB.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  refine le_trans (lintegral_mono fun q => ?_) hfatou
  have hD := lwB_nonneg hE q.1 q.2 (c := c) (β := β)
  have hc0 := hc.nonneg q.1 q.2
  have he := exp_pos (-(M.ρ * q.1))
  have hdevlim : Tendsto (fun n => M.lwDev E c β (εn n) q.1 q.2) atTop (𝓝 (c q.1 q.2)) := by
    unfold lwDev
    have := (((tendsto_const_nhds (x := (1:ℝ))).sub (hεlim.mul_const (lwI E q.1 q.2))).mul_const
      (c q.1 q.2)).add (hεlim.mul_const (M.lwB E c β q.1 q.2))
    simpa using this
  unfold muE
  by_cases hcpos : 0 < c q.1 q.2
  · simp only [hcpos, ↓reduceIte]
    rw [← ENNReal.ofReal_mul (mul_nonneg he.le hD)]
    have hlim : Tendsto (fun n => ENNReal.ofReal (A n q)) atTop
        (𝓝 (ENNReal.ofReal (exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2 *
          c q.1 q.2 ^ (-M.γ)))) := by
      refine ENNReal.tendsto_ofReal ?_
      rw [hA]
      have h1 := ((Real.continuousAt_rpow_const _ (-M.γ) (Or.inl hcpos.ne')).tendsto.comp
        hdevlim)
      have := (h1.mul_const (M.lwB E c β q.1 q.2)).const_mul (exp (-(M.ρ * q.1)))
      refine this.congr' (Eventually.of_forall fun n => rfl) |>.trans ?_
      rw [show exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.lwB E c β q.1 q.2) =
        exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2 * c q.1 q.2 ^ (-M.γ) by ring]
    rw [hlim.liminf_eq]
  · simp only [hcpos, ↓reduceIte]
    have hc00 : c q.1 q.2 = 0 := le_antisymm (not_lt.mp hcpos) hc0
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · rw [← hD0, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact zero_le
    · rw [ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity)]
      have hlim : Tendsto (fun n => ENNReal.ofReal (A n q)) atTop (𝓝 ⊤) := by
        refine ENNReal.tendsto_ofReal_atTop.comp ?_
        have hpos : Tendsto εn atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hεlim, Eventually.of_forall hε0⟩
        have h1 := (tendsto_rpow_neg_nhdsGT_zero (y := -M.γ) (by linarith [M.hγ])).comp hpos
        have h2 := h1.atTop_mul_const (r := exp (-(M.ρ * q.1)) * M.lwB E c β q.1 q.2 *
          M.lwB E c β q.1 q.2 ^ (-M.γ)) (by positivity)
        refine h2.congr fun n => ?_
        rw [hA]
        simp only [Function.comp]
        unfold lwDev
        rw [hc00, mul_zero, zero_add, Real.mul_rpow (hε0 n).le hD]
        ring
      rw [hlim.liminf_eq]

end FOC

end Model

end MFG.Household
