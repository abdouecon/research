import MFGExistence.Prop11iiiPop

/-!
# Proposition 11 (iii): Dynkin's formula and the forward equation, in plan form

Between income switches, the state `(a(t), j(t))` of a household moves deterministically with
velocity `y_j + r a - c`, and the income state switches at rate `λ_j`. For test functions `φ_j`
that are continuously differentiable, Dynkin's formula for this piecewise deterministic process
(the proof of Proposition 11 (iii)) is (`prop11_iii_dynkin`)
`E φ_{j(t)}(a(t)) = E φ_{j₀}(a₀) +
  ∫₀ᵗ E[φ'_{j}(a) (y_j + r a - c) + λ_j (φ_{-j}(a) - φ_j(a))]_{j = j(τ), a = a(τ)} dτ`,
for every plan that is bounded on `[0, T]` and every `t ∈ [0, T]`. Households at the borrowing
limit enter through the values of `φ_j` and of the drift there, which is how a point mass at the
limit enters the measure valued forward equation.

When consumption is given by a rule of the state, the date and the income state, so that the
drift is a saving rule `s_j(a, τ)` along the paths (part (i) of Proposition 11 gives such a rule),
the formula is the time integrated, measure valued Kolmogorov forward equation for the law
`G(τ)` of `(a(τ), j(τ))` (`prop11_iii_forward`):
`∫ φ dG(t) = ∫ φ dG₀ + ∫₀ᵗ ∫ (φ'_j(a) s_j(a, τ) + λ_j (φ_{-j}(a) - φ_j(a))) dG(τ) dτ`.
No feasibility is needed: the formula holds for every bounded plan.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal Interval

/-- Clamping to `[-A, A]`. -/
noncomputable def clampA (A a : ℝ) : ℝ := max (-A) (min a A)

lemma clampA_mem {A : ℝ} (hA : 0 ≤ A) (a : ℝ) : clampA A a ∈ Icc (-A) A :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma clampA_eq {A a : ℝ} (h : |a| ≤ A) : clampA A a = a := by
  unfold clampA
  rw [min_eq_left (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

lemma continuous_clampA (A : ℝ) : Continuous (clampA A) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- A continuous function is bounded on `[-A, A]`, for both income states. -/
lemma exists_bound_Icc {f : Bool → ℝ → ℝ} (hf : ∀ b, Continuous (f b)) (A : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ b, ∀ a ∈ Icc (-A) A, |f b a| ≤ K := by
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf true).continuousOn
    (s := Icc (-A) A)
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf false).continuousOn
    (s := Icc (-A) A)
  refine ⟨max (max K1 K2) 0, le_max_right _ _, fun b a ha => ?_⟩
  cases b
  · have := hK2 a ha; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have := hK1 a ha; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))

namespace Model

variable (M : Model)

lemma pw_eq_wpath (c : ℝ → IState × Path → ℝ) (s : ℝ) (p : IState × Path) :
    M.pw c s p = M.wpath p.1.1 (fun u => state p.1.2 u p.2) (fun u => c u p) s := by
  rw [M.pw_eq]; rfl

/-- Wealth at a date `s > 0` depends only on the history strictly before `s`. -/
lemma pw_sameBefore {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {s : ℝ} (hs : 0 < s)
    (x : IState) {ω ω' : Path} (hω : Nice ω) (hω' : Nice ω') (h : SameBefore s ω ω') :
    M.pw c s (x, ω) = M.pw c s (x, ω') := by
  rw [M.pw_eq, M.pw_eq]
  congr 2
  refine intervalIntegral.integral_congr_Ioo_of_le hs.le fun τ hτ => ?_
  have hst : state x.2 τ ω = state x.2 τ ω' := by
    unfold state; rw [h τ hτ.1.le hτ.2]
  have hsh : SameHist τ ω ω' := fun u hu => h u hu.1 (lt_of_le_of_lt hu.2 hτ.2)
  simp only
  rw [hst, hc.adapted τ hτ.1.le x ω ω' hω hω' hsh]

/-- A bound on wealth on `[0, T]` for a plan bounded by `Cb` on `[0, T]`. -/
noncomputable def Abd (A0 Cb : ℝ) : ℝ :=
  exp (M.rhat * M.T) * (|M.abar| + |A0| + M.T * (exp (M.rhat * M.T) * (M.y true + |Cb|)))

lemma Abd_nonneg (A0 Cb : ℝ) : 0 ≤ M.Abd A0 Cb := by
  unfold Abd
  have := M.hT.le
  have := M.y_nonneg true
  positivity

lemma abs_le_Abd {A0 Cb a : ℝ} (ha : M.abar ≤ a ∧ a ≤ A0) : |a| ≤ M.Abd A0 Cb := by
  have h1 : |a| ≤ |M.abar| + |A0| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le M.abar, le_abs_self A0, abs_nonneg M.abar,
      abs_nonneg A0, ha.1, ha.2]
  have hE : 1 ≤ exp (M.rhat * M.T) := one_le_exp (mul_nonneg M.rhat_nonneg M.hT.le)
  have h2 : 0 ≤ M.T * (exp (M.rhat * M.T) * (M.y true + |Cb|)) := by
    have := M.hT.le; have := M.y_nonneg true; positivity
  unfold Abd
  nlinarith [abs_nonneg M.abar, abs_nonneg A0]

/-- **Wealth on `[0, T]`.** For a plan bounded by `Cb` on `[0, T]` and initial wealth in
`[a̲, A₀]`, `|a(s)| ≤ Abd A₀ Cb` on `[0, T]`. -/
lemma abs_pw_le {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {A0 Cb : ℝ} {p : IState × Path}
    (ha : M.abar ≤ p.1.1 ∧ p.1.1 ≤ A0) (hcb : ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → c s p ≤ Cb)
    {s : ℝ} (hs : s ∈ Icc 0 M.T) : |M.pw c s p| ≤ M.Abd A0 Cb := by
  have hE : exp (M.R s) ≤ exp (M.rhat * M.T) :=
    exp_le_exp.mpr (le_trans (M.R_le s hs.1) (mul_le_mul_of_nonneg_left hs.2 M.rhat_nonneg))
  have hI : |∫ τ in (0:ℝ)..s, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)| ≤
      exp (M.rhat * M.T) * (M.y true + |Cb|) * M.T := by
    have hb : ∀ᵐ τ, τ ∈ Ι 0 s → ‖exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)‖ ≤
        exp (M.rhat * M.T) * (M.y true + |Cb|) := by
      filter_upwards [hcb] with τ hτ hτI
      rw [uIoc_of_le hs.1] at hτI
      have hτT : τ ∈ Icc 0 M.T := ⟨hτI.1.le, hτI.2.trans hs.2⟩
      have hc0 := hc.nonneg τ p
      have hcτ := hτ hτT
      have hy := M.y_le (state p.1.2 τ p.2)
      have hy0 := M.y_nonneg (state p.1.2 τ p.2)
      have hexp : exp (-M.R τ) ≤ exp (M.rhat * M.T) :=
        exp_le_exp.mpr (le_trans (M.neg_R_le τ hτT.1)
          (mul_le_mul_of_nonneg_left hτT.2 M.rhat_nonneg))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have habs : |M.y (state p.1.2 τ p.2) - c τ p| ≤ M.y true + |Cb| := by
        rw [abs_le]; constructor <;> linarith [le_abs_self Cb]
      exact mul_le_mul hexp habs (abs_nonneg _) (exp_pos _).le
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
    rw [sub_zero, abs_of_nonneg hs.1, Real.norm_eq_abs] at this
    refine this.trans (mul_le_mul_of_nonneg_left hs.2 ?_)
    have := M.y_nonneg true
    positivity
  have h0 : |p.1.1| ≤ |M.abar| + |A0| := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le M.abar, le_abs_self A0, abs_nonneg M.abar,
      abs_nonneg A0, ha.1, ha.2]
  rw [M.pw_eq, abs_mul, abs_of_pos (exp_pos _)]
  calc exp (M.R s) * |p.1.1 + ∫ τ in (0:ℝ)..s, exp (-M.R τ) * (M.y (state p.1.2 τ p.2) - c τ p)|
      ≤ exp (M.rhat * M.T) * (|M.abar| + |A0| + exp (M.rhat * M.T) * (M.y true + |Cb|) * M.T) :=
        mul_le_mul hE (le_trans (abs_add_le _ _) (by linarith)) (abs_nonneg _) (exp_pos _).le
    _ = M.Abd A0 Cb := by unfold Abd; ring

/-- Almost every household has a path of the canonical space, initial wealth in `[a̲, A₀]`, and
consumption bounded by `Cb` at almost every date of `[0, T]`. -/
lemma ae_good {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {c : ℝ → IState × Path → ℝ} {Cb : ℝ}
    (hb : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ Cb) :
    ∀ᵐ p ∂(M.popP ν), Nice p.2 ∧ (M.abar ≤ p.1.1 ∧ p.1.1 ≤ A0) ∧
      ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → c s p ≤ Cb := by
  unfold pmeasI at hb
  have h1 := ae_ae_swap hb
  filter_upwards [M.lk_ae_nice ν, M.ae_popP_of_ae hsupp, h1] with p hn ha hcp
  refine ⟨hn, ha, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ici] at hcp
  filter_upwards [hcp] with s hs hsT
  exact hs hsT.1 hsT

lemma intervalIntegrable_sec {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {Cb : ℝ}
    {p : IState × Path} (hcb : ∀ᵐ s ∂volume, s ∈ Icc 0 M.T → c s p ≤ Cb) {t : ℝ}
    (ht : t ∈ Icc 0 M.T) : IntervalIntegrable (fun s => c s p) volume 0 t := by
  refine (intervalIntegrable_const (c := |Cb|)).mono_fun
    (hc.meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hcb] with s hs hsI
  rw [uIoc_of_le ht.1] at hsI
  have := hs ⟨hsI.1.le, hsI.2.trans ht.2⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _), abs_abs]
  exact this.trans (le_abs_self _)

/-! ## The clamped processes -/

/-- The jump of the test function at the `(k+1)`-th switch at date `s`, with wealth clamped to
`[-A, A]`: from `φ_{j_k}` to `φ_{-j_k}`, where `j_k` is the income state after `k` switches. -/
noncomputable def jumpC (A : ℝ) (φ : Bool → ℝ → ℝ) (c : ℝ → IState × Path → ℝ) (k : ℕ) (s : ℝ)
    (p : IState × Path) : ℝ :=
  φ (!xor p.1.2 k.bodd) (clampA A (M.pw c s p)) - φ (xor p.1.2 k.bodd) (clampA A (M.pw c s p))

/-- The change of the test function between switches, `φ'_{j}(a) (y_j + r a - c)`, with wealth
clamped to `[-A, A]` and consumption to `[0, max Cb 0]`. -/
noncomputable def driftC (A Cb : ℝ) (φ : Bool → ℝ → ℝ) (c : ℝ → IState × Path → ℝ) (s : ℝ)
    (p : IState × Path) : ℝ :=
  deriv (φ (state p.1.2 s p.2)) (clampA A (M.pw c s p)) *
    (M.y (state p.1.2 s p.2) + M.r s * clampA A (M.pw c s p) - min (c s p) (max Cb 0))

/-- The compensator of the jumps, `λ_{j(s)} (φ_{-j(s)} - φ_{j(s)})(a(s))`, clamped. -/
noncomputable def lamC (A : ℝ) (φ : Bool → ℝ → ℝ) (c : ℝ → IState × Path → ℝ) (s : ℝ)
    (p : IState × Path) : ℝ :=
  M.lam (state p.1.2 s p.2) * M.jumpC A φ c (njumps s p.2) s p

section Clamped

variable {M} {A : ℝ} {φ : Bool → ℝ → ℝ} {c : ℝ → IState × Path → ℝ}

lemma measurable_jumpC (hφ : ∀ b, Continuous (φ b)) (hc : Measurable (Function.uncurry c))
    (k : ℕ) : Measurable (Function.uncurry (M.jumpC A φ c k)) := by
  have hφc : ∀ b, Measurable fun q : ℝ × (IState × Path) => φ b (clampA A (M.pw c q.1 q.2)) :=
    fun b => (hφ b).measurable.comp ((continuous_clampA A).measurable.comp
      (M.measurable_pw_joint hc))
  have h1 : Measurable fun q : ℝ × (IState × Path) =>
      φ (!xor q.2.1.2 k.bodd) (clampA A (M.pw c q.1 q.2)) :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => φ b (clampA A (M.pw c q.1 q.2)))
      ((measurable_from_top (f := fun b : Bool => !xor b k.bodd)).comp measurable_snd.fst.snd)
      hφc
  have h2 : Measurable fun q : ℝ × (IState × Path) =>
      φ (xor q.2.1.2 k.bodd) (clampA A (M.pw c q.1 q.2)) :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => φ b (clampA A (M.pw c q.1 q.2)))
      ((measurable_from_top (f := fun b : Bool => xor b k.bodd)).comp measurable_snd.fst.snd)
      hφc
  have h : Measurable fun q : ℝ × (IState × Path) =>
      φ (!xor q.2.1.2 k.bodd) (clampA A (M.pw c q.1 q.2)) -
        φ (xor q.2.1.2 k.bodd) (clampA A (M.pw c q.1 q.2)) := h1.sub h2
  exact h

lemma abs_jumpC_le (hA : 0 ≤ A) {K : ℝ} (hK : ∀ b, ∀ a ∈ Icc (-A) A, |φ b a| ≤ K) (k : ℕ)
    (s : ℝ) (p : IState × Path) : |M.jumpC A φ c k s p| ≤ 2 * K := by
  have h1 := hK (!xor p.1.2 k.bodd) _ (clampA_mem hA (M.pw c s p))
  have h2 := hK (xor p.1.2 k.bodd) _ (clampA_mem hA (M.pw c s p))
  unfold jumpC
  calc _ ≤ |φ (!xor p.1.2 k.bodd) (clampA A (M.pw c s p))| +
        |φ (xor p.1.2 k.bodd) (clampA A (M.pw c s p))| := abs_sub _ _
    _ ≤ 2 * K := by linarith

lemma predProcR_jumpC (hc : IsPPlan c) (k : ℕ) (x : IState) :
    PredProcR fun s ω => M.jumpC A φ c k s (x, ω) := fun s hs ω ω' h1 h2 h => by
  simp only [jumpC]
  rw [M.pw_sameBefore hc hs x h1 h2 h]

lemma jumpC_eq (k : ℕ) {s : ℝ} {p : IState × Path} (h : |M.pw c s p| ≤ A) :
    M.jumpC A φ c k s p =
      φ (!xor p.1.2 k.bodd) (M.pw c s p) - φ (xor p.1.2 k.bodd) (M.pw c s p) := by
  simp only [jumpC, clampA_eq h]

lemma measurable_driftC (hφ : ∀ b, ContDiff ℝ 1 (φ b)) (hc : Measurable (Function.uncurry c))
    (Cb : ℝ) : Measurable (Function.uncurry (M.driftC A Cb φ c)) := by
  have hpw := M.measurable_pw_joint hc
  have h1 : Measurable fun q : ℝ × (IState × Path) =>
      deriv (φ (state q.2.1.2 q.1 q.2.2)) (clampA A (M.pw c q.1 q.2)) :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) =>
      deriv (φ b) (clampA A (M.pw c q.1 q.2))) measurable_state_joint
      (fun b => ((hφ b).continuous_deriv le_rfl).measurable.comp
        ((continuous_clampA A).measurable.comp hpw))
  have h2 : Measurable fun q : ℝ × (IState × Path) =>
      M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * clampA A (M.pw c q.1 q.2) -
        min (c q.1 q.2) (max Cb 0) :=
    (((measurable_from_top (f := M.y)).comp measurable_state_joint).add
      ((M.hr_meas.comp measurable_fst).mul ((continuous_clampA A).measurable.comp hpw))).sub
      (hc.min measurable_const)
  have h : Measurable fun q : ℝ × (IState × Path) =>
      deriv (φ (state q.2.1.2 q.1 q.2.2)) (clampA A (M.pw c q.1 q.2)) *
        (M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * clampA A (M.pw c q.1 q.2) -
          min (c q.1 q.2) (max Cb 0)) := h1.mul h2
  exact h

lemma abs_driftC_le (hA : 0 ≤ A) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ b, ∀ a ∈ Icc (-A) A, |deriv (φ b) a| ≤ K) (hc0 : ∀ s p, 0 ≤ c s p) (Cb s : ℝ)
    (p : IState × Path) :
    |M.driftC A Cb φ c s p| ≤ K * (M.y true + M.rhat * A + max Cb 0) := by
  have hd := hK (state p.1.2 s p.2) _ (clampA_mem hA (M.pw c s p))
  have hcl := clampA_mem hA (M.pw c s p)
  have hy := M.y_le (state p.1.2 s p.2)
  have hy0 := M.y_nonneg (state p.1.2 s p.2)
  have hr := M.abs_r_le s
  have hm0 : 0 ≤ min (c s p) (max Cb 0) := le_min (hc0 s p) (le_max_right _ _)
  have hm1 : min (c s p) (max Cb 0) ≤ max Cb 0 := min_le_right _ _
  have hra : |M.r s * clampA A (M.pw c s p)| ≤ M.rhat * A := by
    rw [abs_mul]
    exact mul_le_mul hr (abs_le.mpr ⟨hcl.1, hcl.2⟩) (abs_nonneg _) M.rhat_nonneg
  have h2 : |M.y (state p.1.2 s p.2) + M.r s * clampA A (M.pw c s p) -
      min (c s p) (max Cb 0)| ≤ M.y true + M.rhat * A + max Cb 0 := by
    rw [abs_le] at hra ⊢
    constructor <;> linarith [hra.1, hra.2]
  unfold driftC
  rw [abs_mul]
  exact mul_le_mul hd h2 (abs_nonneg _) hK0

lemma driftC_eq {Cb s : ℝ} {p : IState × Path} (h : |M.pw c s p| ≤ A) (hcs : c s p ≤ Cb) :
    M.driftC A Cb φ c s p = deriv (φ (state p.1.2 s p.2)) (M.pw c s p) *
      (M.y (state p.1.2 s p.2) + M.r s * M.pw c s p - c s p) := by
  simp only [driftC, clampA_eq h, min_eq_left (hcs.trans (le_max_left Cb 0))]

lemma measurable_lamC (hφ : ∀ b, Continuous (φ b)) (hc : Measurable (Function.uncurry c)) :
    Measurable (Function.uncurry (M.lamC A φ c)) := by
  have hgN : Measurable fun q : ℝ × (IState × Path) =>
      M.jumpC A φ c (njumps q.1 q.2.2) q.1 q.2 := by
    have h : Measurable fun q : ℕ × (ℝ × (IState × Path)) => M.jumpC A φ c q.1 q.2.1 q.2.2 :=
      measurable_from_prod_countable_right fun k => measurable_jumpC (M := M) (A := A) hφ hc k
    have h2 := h.comp (measurable_njumps_joint.prodMk measurable_id')
    simpa only [Function.comp_def] using h2
  have h : Measurable fun q : ℝ × (IState × Path) =>
      M.lam (state q.2.1.2 q.1 q.2.2) * M.jumpC A φ c (njumps q.1 q.2.2) q.1 q.2 :=
    ((measurable_from_top (f := M.lam)).comp measurable_state_joint).mul hgN
  exact h

lemma abs_lamC_le (hA : 0 ≤ A) {K : ℝ} (hK : ∀ b, ∀ a ∈ Icc (-A) A, |φ b a| ≤ K) (s : ℝ)
    (p : IState × Path) :
    |M.lamC A φ c s p| ≤ max (M.lam true) (M.lam false) * (2 * K) := by
  obtain ⟨h1, h2⟩ := M.lam_bounds (state p.1.2 s p.2)
  unfold lamC
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_mul h2 (abs_jumpC_le hA hK _ _ _) (abs_nonneg _) (h1.trans h2)

lemma lamC_eq {s : ℝ} {p : IState × Path} (h : |M.pw c s p| ≤ A) :
    M.lamC A φ c s p = M.lam (state p.1.2 s p.2) *
      (φ (!state p.1.2 s p.2) (M.pw c s p) - φ (state p.1.2 s p.2) (M.pw c s p)) := by
  simp only [lamC, jumpC, clampA_eq h, state]

end Clamped

/-- **Proposition 11 (iii), Dynkin's formula for the population.** For a plan bounded on
`[0, T]`, test functions `φ_j` that are continuously differentiable, and `t ∈ [0, T]`,
`E φ_{j(t)}(a(t)) = ∫ φ_j(a) dG₀ + ∫₀ᵗ E[φ'_{j(τ)}(a(τ)) (y_{j(τ)} + r(τ) a(τ) - c(τ)) +
  λ_{j(τ)} (φ_{-j(τ)}(a(τ)) - φ_{j(τ)}(a(τ)))] dτ`. No feasibility is needed. -/
theorem prop11_iii_dynkin {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {Cb : ℝ}
    (hb : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ Cb)
    {φ : Bool → ℝ → ℝ} (hφ : ∀ b, ContDiff ℝ 1 (φ b)) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    ∫ p, φ (state p.1.2 t p.2) (M.pw c t p) ∂(M.popP ν) =
      (∫ x, φ x.2 x.1 ∂ν) + ∫ τ in (0:ℝ)..t, ∫ p,
        (deriv (φ (state p.1.2 τ p.2)) (M.pw c τ p) *
            (M.y (state p.1.2 τ p.2) + M.r τ * M.pw c τ p - c τ p) +
          M.lam (state p.1.2 τ p.2) *
            (φ (!state p.1.2 τ p.2) (M.pw c τ p) - φ (state p.1.2 τ p.2) (M.pw c τ p)))
        ∂(M.popP ν) := by
  obtain ⟨A, hAdef⟩ : ∃ A, A = M.Abd A0 Cb := ⟨_, rfl⟩
  have hA : 0 ≤ A := hAdef ▸ M.Abd_nonneg A0 Cb
  have hφc : ∀ b, Continuous (φ b) := fun b => (hφ b).continuous
  obtain ⟨K0, -, hK0⟩ := exists_bound_Icc hφc A
  obtain ⟨K1, hK10, hK1⟩ := exists_bound_Icc (fun b => (hφ b).continuous_deriv le_rfl) A
  have hW : ∀ p : IState × Path, M.abar ≤ p.1.1 ∧ p.1.1 ≤ A0 →
      (∀ᵐ s ∂volume, s ∈ Icc 0 M.T → c s p ≤ Cb) → ∀ s ∈ Icc 0 M.T, |M.pw c s p| ≤ A :=
    fun p ha hcb s hs => hAdef ▸ M.abs_pw_le hc ha hcb hs
  -- path by path
  have hpath : ∀ᵐ p ∂(M.popP ν), φ (state p.1.2 t p.2) (M.pw c t p) =
      φ p.1.2 (clampA A p.1.1) + (∫ s in (0:ℝ)..t, M.driftC A Cb φ c s p) +
        ∑ k ∈ Finset.range (njumps t p.2), M.jumpC A φ c k (jt (k + 1) p.2) p := by
    filter_upwards [M.ae_good hsupp hb] with p hp
    obtain ⟨hn, ha, hcb⟩ := hp
    have hcI := M.intervalIntegrable_sec hc hcb ht
    obtain ⟨-, hid⟩ := M.pathwise_dynkin hφ p.1.1 p.1.2 hn ht.1 hcI
    have e0 : clampA A p.1.1 = p.1.1 := clampA_eq (hAdef ▸ M.abs_le_Abd ha)
    have eD : ∫ s in (0:ℝ)..t, M.driftC A Cb φ c s p =
        ∫ s in (0:ℝ)..t, M.dynD φ p.1.1 p.1.2 p.2 (fun u => c u p) s := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hcb] with s hs hsI
      rw [uIoc_of_le ht.1] at hsI
      have hsT : s ∈ Icc 0 M.T := ⟨hsI.1.le, hsI.2.trans ht.2⟩
      rw [driftC_eq (hW p ha hcb s hsT) (hs hsT)]
      have e1 := M.pw_eq_wpath c s p
      simp only [dynD, wdrift, ← e1]
      ring
    have eJ : ∑ k ∈ Finset.range (njumps t p.2), M.jumpC A φ c k (jt (k + 1) p.2) p =
        ∑ k ∈ Finset.range (njumps t p.2),
          M.dynJ φ p.1.1 p.1.2 p.2 (fun u => c u p) k (jt (k + 1) p.2) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := (jt_succ_le_iff hn ht.1 k).mpr (Finset.mem_range.mp hk)
      have hsT : jt (k + 1) p.2 ∈ Icc 0 M.T := ⟨jt_nonneg hn _, hk'.trans ht.2⟩
      rw [jumpC_eq k (hW p ha hcb _ hsT)]
      have e1 := M.pw_eq_wpath c (jt (k + 1) p.2) p
      simp only [dynJ, ← e1]
    rw [e0, eD, eJ, M.pw_eq_wpath c t p]
    linarith [hid]
  -- integrability
  have hφ0i : Integrable (fun p : IState × Path => φ p.1.2 (clampA A p.1.1)) (M.popP ν) := by
    have hm : Measurable fun p : IState × Path => φ p.1.2 (clampA A p.1.1) :=
      measurable_bool_dep (f := fun b (p : IState × Path) => φ b (clampA A p.1.1))
        measurable_fst.snd fun b => (hφc b).measurable.comp
          ((continuous_clampA A).measurable.comp measurable_fst.fst)
    refine Integrable.of_bound hm.aestronglyMeasurable K0 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]; exact hK0 _ _ (clampA_mem hA _)
  have hDcm := measurable_driftC (M := M) (A := A) hφ hc.meas Cb
  have hDcb := abs_driftC_le (M := M) (c := c) hA hK10 hK1 hc.nonneg Cb
  have hDi : Integrable (fun p => ∫ s in (0:ℝ)..t, M.driftC A Cb φ c s p) (M.popP ν) := by
    have h2 := (measurable_intervalIntegral_param' hDcm).comp
      ((measurable_const (a := t)).prodMk measurable_id')
    simp only [Function.comp_def] at h2
    refine Integrable.of_bound h2.aestronglyMeasurable
      (K1 * (M.y true + M.rhat * A + max Cb 0) * t) (ae_of_all _ fun p => ?_)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => M.driftC A Cb φ c s p) (C := K1 * (M.y true + M.rhat * A + max Cb 0))
      fun s _ => by rw [Real.norm_eq_abs]; exact hDcb s p
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  obtain ⟨hSi, hSe⟩ := M.comp_pop_real ν ht.1 (measurable_jumpC (M := M) (A := A) hφc hc.meas)
    (abs_jumpC_le (M := M) (c := c) hA hK0) (predProcR_jumpC (M := M) (A := A) (φ := φ) hc)
  have hφDi : Integrable (fun p : IState × Path =>
      φ p.1.2 (clampA A p.1.1) + ∫ s in (0:ℝ)..t, M.driftC A Cb φ c s p) (M.popP ν) :=
    hφ0i.add hDi
  rw [integral_congr_ae hpath, integral_add hφDi hSi, integral_add hφ0i hDi, hSe]
  -- the initial term
  have hinit : ∫ p, φ p.1.2 (clampA A p.1.1) ∂(M.popP ν) = ∫ x, φ x.2 x.1 ∂ν := by
    have e : (M.popP ν).map Prod.fst = ν := by
      unfold popP; rw [← Measure.fst, Measure.fst_compProd]
    have hm : Measurable fun x : IState => φ x.2 (clampA A x.1) :=
      measurable_bool_dep (f := fun b (x : IState) => φ b (clampA A x.1)) measurable_snd
        fun b => (hφc b).measurable.comp ((continuous_clampA A).measurable.comp measurable_fst)
    have h := integral_map (μ := M.popP ν) (φ := Prod.fst) measurable_fst.aemeasurable
      (f := fun x : IState => φ x.2 (clampA A x.1)) hm.aestronglyMeasurable
    rw [e] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with x hx
    rw [clampA_eq (hAdef ▸ M.abs_le_Abd hx)]
  rw [hinit]
  -- exchange the integrals over dates and households
  have hfin : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) t)) := by
    rw [uIoc_of_le ht.1]; infer_instance
  have hΛm := measurable_lamC (M := M) (A := A) hφc hc.meas
  have hΛb := abs_lamC_le (M := M) (c := c) hA hK0
  have hDint : Integrable (Function.uncurry (M.driftC A Cb φ c))
      ((volume.restrict (uIoc 0 t)).prod (M.popP ν)) :=
    Integrable.of_bound hDcm.aestronglyMeasurable _ (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hDcb q.1 q.2)
  have hΛint : Integrable (Function.uncurry (M.lamC A φ c))
      ((volume.restrict (uIoc 0 t)).prod (M.popP ν)) :=
    Integrable.of_bound hΛm.aestronglyMeasurable _ (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs]; exact hΛb q.1 q.2)
  have hswapD := intervalIntegral_integral_swap hDint
  have hswapΛ := intervalIntegral_integral_swap hΛint
  have eΛ : ∀ p : IState × Path, (∫ s in (0:ℝ)..t,
      M.lam (state p.1.2 s p.2) * M.jumpC A φ c (njumps s p.2) s p) =
        ∫ s in (0:ℝ)..t, M.lamC A φ c s p := fun p => rfl
  simp only [eΛ]
  rw [← hswapD, ← hswapΛ, add_assoc]
  congr 1
  have hDtI : IntervalIntegrable (fun s => ∫ p, M.driftC A Cb φ c s p ∂(M.popP ν)) volume 0 t :=
    intervalIntegrable_iff.mpr hDint.integral_prod_left
  have hΛtI : IntervalIntegrable (fun s => ∫ p, M.lamC A φ c s p ∂(M.popP ν)) volume 0 t :=
    intervalIntegrable_iff.mpr hΛint.integral_prod_left
  rw [← intervalIntegral.integral_add hDtI hΛtI]
  -- almost every date: almost every household consumes at most `Cb`
  have hdates := (ae_restrict_iff' measurableSet_Icc).mp
    (ae_dates_of_ae (M := M) (P := fun q => c q.1 q.2 ≤ Cb) hb)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hdates] with τ hτ hτI
  rw [uIoc_of_le ht.1] at hτI
  have hτT : τ ∈ Icc 0 M.T := ⟨hτI.1.le, hτI.2.trans ht.2⟩
  have hDτm : Measurable fun p : IState × Path => M.driftC A Cb φ c τ p := by
    have h2 := hDcm.comp ((measurable_const (a := τ)).prodMk measurable_id')
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h2
  have hΛτm : Measurable fun p : IState × Path => M.lamC A φ c τ p := by
    have h2 := hΛm.comp ((measurable_const (a := τ)).prodMk measurable_id')
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h2
  have hDτ : Integrable (fun p => M.driftC A Cb φ c τ p) (M.popP ν) :=
    Integrable.of_bound hDτm.aestronglyMeasurable _
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hDcb τ p)
  have hΛτ : Integrable (fun p => M.lamC A φ c τ p) (M.popP ν) :=
    Integrable.of_bound hΛτm.aestronglyMeasurable _
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hΛb τ p)
  rw [← integral_add hDτ hΛτ]
  refine integral_congr_ae ?_
  filter_upwards [M.ae_good hsupp hb, (hτ hτT).2] with p hp hcτ
  obtain ⟨-, ha, hcb⟩ := hp
  have hWτ := hW p ha hcb τ hτT
  rw [driftC_eq hWτ hcτ, lamC_eq hWτ]

/-- The law `G(τ)` of the state `(a(τ), j(τ))` of a household under a plan. -/
noncomputable def lawG (ν : Measure IState) (c : ℝ → IState × Path → ℝ) (τ : ℝ) :
    Measure IState :=
  (M.popP ν).map fun p => (M.pw c τ p, state p.1.2 τ p.2)

/-- **Proposition 11 (iii), the forward equation.** If, along almost every path and at almost
every date of `[0, T]`, the drift of wealth is given by a saving rule `s_j(a, τ)` of the income
state, wealth and the date (part (i) of Proposition 11 gives such a rule for the optimal plan),
then the law `G(τ)` of `(a(τ), j(τ))` solves the measure valued Kolmogorov forward equation, in
time integrated form, with initial condition `G₀ = ν`:
`∫ φ dG(t) = ∫ φ dG₀ + ∫₀ᵗ ∫ (φ'_j(a) s_j(a, τ) + λ_j (φ_{-j}(a) - φ_j(a))) dG(τ) dτ`
for every pair of continuously differentiable test functions `φ_j` and every `t ∈ [0, T]`.
A point mass at the borrowing limit enters through the values of `φ_j` and `s_j` there. -/
theorem prop11_iii_forward {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {Cb : ℝ}
    (hb : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ Cb)
    {sv : Bool → ℝ → ℝ → ℝ} (hsv : ∀ j, Measurable (Function.uncurry (sv j)))
    (hfeed : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T →
      M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.pw c q.1 q.2 - c q.1 q.2 =
        sv (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1)
    {φ : Bool → ℝ → ℝ} (hφ : ∀ b, ContDiff ℝ 1 (φ b)) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    ∫ z, φ z.2 z.1 ∂(M.lawG ν c t) = (∫ z, φ z.2 z.1 ∂ν) +
      ∫ τ in (0:ℝ)..t, ∫ z, (deriv (φ z.2) z.1 * sv z.2 z.1 τ +
        M.lam z.2 * (φ (!z.2) z.1 - φ z.2 z.1)) ∂(M.lawG ν c τ) := by
  have hpw := M.measurable_pw_joint hc.meas
  have hF : ∀ τ, Measurable fun p : IState × Path => (M.pw c τ p, state p.1.2 τ p.2) := by
    intro τ
    have h1 : Measurable fun p : IState × Path => M.pw c τ p := by
      have h2 := hpw.comp ((measurable_const (a := τ)).prodMk measurable_id')
      simpa only [Function.comp_def] using h2
    exact h1.prodMk (measurable_state_pop τ)
  have hφm : Measurable fun z : IState => φ z.2 z.1 :=
    measurable_bool_dep (f := fun b (z : IState) => φ b z.1) measurable_snd
      fun b => (hφ b).continuous.measurable.comp measurable_fst
  have hHm : ∀ τ, Measurable fun z : IState => deriv (φ z.2) z.1 * sv z.2 z.1 τ +
      M.lam z.2 * (φ (!z.2) z.1 - φ z.2 z.1) := by
    intro τ
    have h1 : Measurable fun z : IState => deriv (φ z.2) z.1 :=
      measurable_bool_dep (f := fun b (z : IState) => deriv (φ b) z.1) measurable_snd
        fun b => ((hφ b).continuous_deriv le_rfl).measurable.comp measurable_fst
    have h2 : Measurable fun z : IState => sv z.2 z.1 τ :=
      measurable_bool_dep (f := fun b (z : IState) => sv b z.1 τ) measurable_snd fun b => by
        have h3 : Measurable fun z : IState => Function.uncurry (sv b) (z.1, τ) :=
          (hsv b).comp (measurable_fst.prodMk measurable_const)
        simpa only [Function.uncurry_apply_pair] using h3
    have h3 : Measurable fun z : IState => M.lam z.2 :=
      (measurable_from_top (f := M.lam)).comp measurable_snd
    have h4 : Measurable fun z : IState => φ (!z.2) z.1 :=
      measurable_bool_dep (f := fun b (z : IState) => φ b z.1)
        ((measurable_from_top (f := fun b : Bool => !b)).comp measurable_snd)
        fun b => (hφ b).continuous.measurable.comp measurable_fst
    exact (h1.mul h2).add (h3.mul (h4.sub hφm))
  have hmapL : ∫ z, φ z.2 z.1 ∂(M.lawG ν c t) =
      ∫ p, φ (state p.1.2 t p.2) (M.pw c t p) ∂(M.popP ν) := by
    unfold lawG
    rw [integral_map (hF t).aemeasurable hφm.aestronglyMeasurable]
  have hmapR : ∀ τ, ∫ z, (deriv (φ z.2) z.1 * sv z.2 z.1 τ +
      M.lam z.2 * (φ (!z.2) z.1 - φ z.2 z.1)) ∂(M.lawG ν c τ) =
      ∫ p, (deriv (φ (state p.1.2 τ p.2)) (M.pw c τ p) *
          sv (state p.1.2 τ p.2) (M.pw c τ p) τ +
        M.lam (state p.1.2 τ p.2) *
          (φ (!state p.1.2 τ p.2) (M.pw c τ p) - φ (state p.1.2 τ p.2) (M.pw c τ p)))
        ∂(M.popP ν) := by
    intro τ
    unfold lawG
    rw [integral_map (hF τ).aemeasurable (hHm τ).aestronglyMeasurable]
  rw [hmapL, M.prop11_iii_dynkin hsupp hc hb hφ ht]
  congr 1
  have hdates := (ae_restrict_iff' measurableSet_Icc).mp
    (ae_dates_of_ae (M := M) (P := fun q =>
      M.y (state q.2.1.2 q.1 q.2.2) + M.r q.1 * M.pw c q.1 q.2 - c q.1 q.2 =
        sv (state q.2.1.2 q.1 q.2.2) (M.pw c q.1 q.2) q.1) hfeed)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hdates] with τ hτ hτI
  rw [uIoc_of_le ht.1] at hτI
  have hτT : τ ∈ Icc 0 M.T := ⟨hτI.1.le, hτI.2.trans ht.2⟩
  rw [hmapR τ]
  refine integral_congr_ae ?_
  filter_upwards [(hτ hτT).2] with p hp
  rw [hp]

end Model

end MFG.Household
