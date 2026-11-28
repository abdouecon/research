import MFGExistence.Dynkin15Path

/-!
# Dynkin's formula along the optimal path (Lemma 15)

The proof of Lemma 15 (v13) derives Dynkin's formula for `ζ` and for `N` along the household's
optimal path: "the fundamental theorem of calculus between switches, plus the compensator of the
income jumps, stopped at `τ_δ ∧ T'`". `dynkinAt_of_feedback` proves it (`DynkinAt`, stopped when
wealth first falls to `δ ∈ (0, a)` or at an elapsed time `σ₁ < T - t`) for every function `f` that
is continuous on `(a̲, ∞) × [0, T)` with continuous partial derivatives `fa`, `ft` there and
Fréchet derivative `(fa, ft)` on `(a̲, ∞) × (0, T)`, along the path of a plan that follows the
feedback rule `c = c_j(a, t)` above the limit, with `c_j` and `∂ₐ c_j` continuous.

* Along each path (`pathwise15`, `Dynkin15Path.lean`), the discounted `f` at the stopping time is
  `f_j(a, t)` plus the integral of the discounted drift plus the jumps at the switches.
* The expected sum of the jumps is the expected integral of `λ_j (f_{-j} - f_j)` times the discount
  factor (`comp_pop_real`, the compensator of the switches), applied to the jump process cut off
  at the stopping time by the predictable `stopSet` and truncated to a compact set of states.
* The drift plus `λ_j (f_{-j} - f_j)` is the generator `gen f fa ft`.

All terms are bounded: before the stopping time, wealth stays in `[δ, Ā]` and dates in
`[t, t + σ₁]`, a compact subset of `(a̲, ∞) × [0, T)` on which `f`, `fa`, `ft`, `c_j` and `∂ₐ c_j`
are bounded.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped Interval NNReal ENNReal

/-- A family of two functions continuous on a compact set is bounded there. -/
lemma exists_bound_bool {g : Bool → ℝ → ℝ → ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hg : ∀ i, ContinuousOn (fun q : ℝ × ℝ => g i q.1 q.2) K) :
    ∃ B, 0 ≤ B ∧ ∀ i, ∀ q ∈ K, |g i q.1 q.2| ≤ B := by
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (hg true)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (hg false)
  refine ⟨max (max B1 B2) 0, le_max_right _ _, fun i q hq => ?_⟩
  cases i
  · have := hB2 q hq; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
  · have := hB1 q hq; rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))

namespace Model

variable {M : Model} {t a : ℝ} {j : Bool} {c : ℝ → Path → ℝ}

/-! ## Truncation to a compact set of states -/

/-- `g_b` on `K`, and `0` elsewhere. -/
noncomputable def kcut (K : Set (ℝ × ℝ)) (g : Bool → ℝ → ℝ → ℝ) (b : Bool) (q : ℝ × ℝ) : ℝ :=
  K.indicator (fun q => g b q.1 q.2) q

lemma kcut_of_mem {K : Set (ℝ × ℝ)} {g : Bool → ℝ → ℝ → ℝ} {b : Bool} {q : ℝ × ℝ} (hq : q ∈ K) :
    kcut K g b q = g b q.1 q.2 :=
  indicator_of_mem hq _

lemma measurable_kcut {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) {g : Bool → ℝ → ℝ → ℝ}
    (hg : ∀ b, ContinuousOn (fun q : ℝ × ℝ => g b q.1 q.2) K) (b : Bool) :
    Measurable (kcut K g b) :=
  measurable_indicator_of_continuousOn' hK (hg b)

lemma abs_kcut_le {K : Set (ℝ × ℝ)} {g : Bool → ℝ → ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ b, ∀ q ∈ K, |g b q.1 q.2| ≤ B) (b : Bool) (q : ℝ × ℝ) : |kcut K g b q| ≤ B := by
  unfold kcut
  by_cases hq : q ∈ K
  · rw [indicator_of_mem hq]; exact hB b q hq
  · rw [indicator_of_notMem hq, abs_zero]; exact hB0

/-- The generator, with `f`, `fa`, `ft`, `c` and `∂ₐ c` truncated to `K`. -/
noncomputable def genK (M : Model) (K : Set (ℝ × ℝ)) (f fa ft : Bool → ℝ → ℝ → ℝ) (b : Bool)
    (q : ℝ × ℝ) : ℝ :=
  kcut K ft b q + (M.y b + M.r q.2 * q.1 - kcut K M.cfun b q) * kcut K fa b q +
    M.lam b * (kcut K f (!b) q - kcut K f b q) -
    (M.ρ - M.r q.2 + kcut K M.cderiv b q) * kcut K f b q

lemma genK_of_mem {K : Set (ℝ × ℝ)} {f fa ft : Bool → ℝ → ℝ → ℝ} {b : Bool} {q : ℝ × ℝ}
    (hq : q ∈ K) : M.genK K f fa ft b q = M.gen f fa ft b q.1 q.2 := by
  simp only [genK, kcut_of_mem hq, gen, saving, xi]

lemma measurable_genK {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) {f fa ft : Bool → ℝ → ℝ → ℝ}
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hfa : ∀ b, ContinuousOn (fun q : ℝ × ℝ => fa b q.1 q.2) K)
    (hft : ∀ b, ContinuousOn (fun q : ℝ × ℝ => ft b q.1 q.2) K)
    (hcc : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cfun b q.1 q.2) K)
    (hcd : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cderiv b q.1 q.2) K) (b : Bool) :
    Measurable (M.genK K f fa ft b) := by
  have hr : Measurable fun q : ℝ × ℝ => M.r q.2 := M.hr_meas.comp measurable_snd
  unfold genK
  exact (((measurable_kcut hK hft b).add (((measurable_const.add (hr.mul measurable_fst)).sub
    (measurable_kcut hK hcc b)).mul (measurable_kcut hK hfa b))).add
    (measurable_const.mul ((measurable_kcut hK hf (!b)).sub (measurable_kcut hK hf b)))).sub
    (((measurable_const.sub hr).add (measurable_kcut hK hcd b)).mul (measurable_kcut hK hf b))

lemma abs_genK_le {K : Set (ℝ × ℝ)} {f fa ft : Bool → ℝ → ℝ → ℝ} {A Bf Ba Bt Bc Bd : ℝ}
    (hKA : ∀ q ∈ K, |q.1| ≤ A) (hBf0 : 0 ≤ Bf) (hBa0 : 0 ≤ Ba) (hBt0 : 0 ≤ Bt) (hBc0 : 0 ≤ Bc)
    (hBd0 : 0 ≤ Bd) (hA0 : 0 ≤ A)
    (hBf : ∀ b, ∀ q ∈ K, |f b q.1 q.2| ≤ Bf) (hBa : ∀ b, ∀ q ∈ K, |fa b q.1 q.2| ≤ Ba)
    (hBt : ∀ b, ∀ q ∈ K, |ft b q.1 q.2| ≤ Bt) (hBc : ∀ b, ∀ q ∈ K, |M.cfun b q.1 q.2| ≤ Bc)
    (hBd : ∀ b, ∀ q ∈ K, |M.cderiv b q.1 q.2| ≤ Bd) (b : Bool) (q : ℝ × ℝ) :
    |M.genK K f fa ft b q| ≤ Bt + (M.y true + M.rhat * A + Bc) * Ba +
      max (M.lam true) (M.lam false) * (2 * Bf) + (|M.ρ| + M.rhat + Bd) * Bf := by
  have hlam := M.lam_bounds b
  have hy := M.y_le b
  have hy0 := M.y_nonneg b
  have hr := M.abs_r_le q.2
  by_cases hq : q ∈ K
  · have h1 := abs_kcut_le hBt0 hBt b q
    have h2 := abs_kcut_le hBa0 hBa b q
    have h3 := abs_kcut_le hBf0 hBf b q
    have h4 := abs_kcut_le hBf0 hBf (!b) q
    have h5 := abs_kcut_le hBc0 hBc b q
    have h6 := abs_kcut_le hBd0 hBd b q
    have hq1 := hKA q hq
    have hrq : |M.r q.2 * q.1| ≤ M.rhat * A := by
      rw [abs_mul]; exact mul_le_mul hr hq1 (abs_nonneg _) M.rhat_nonneg
    have hs : |M.y b + M.r q.2 * q.1 - kcut K M.cfun b q| ≤ M.y true + M.rhat * A + Bc := by
      have := abs_sub (M.y b + M.r q.2 * q.1) (kcut K M.cfun b q)
      have := abs_add_le (M.y b) (M.r q.2 * q.1)
      rw [abs_of_nonneg hy0] at this
      linarith
    have hx : |M.ρ - M.r q.2 + kcut K M.cderiv b q| ≤ |M.ρ| + M.rhat + Bd := by
      have := abs_add_le (M.ρ - M.r q.2) (kcut K M.cderiv b q)
      have := abs_sub M.ρ (M.r q.2)
      linarith
    have hd : |kcut K f (!b) q - kcut K f b q| ≤ 2 * Bf := by
      have := abs_sub (kcut K f (!b) q) (kcut K f b q); linarith
    unfold genK
    calc _ ≤ |kcut K ft b q| + |M.y b + M.r q.2 * q.1 - kcut K M.cfun b q| * |kcut K fa b q| +
          M.lam b * |kcut K f (!b) q - kcut K f b q| +
          |M.ρ - M.r q.2 + kcut K M.cderiv b q| * |kcut K f b q| := by
          have e1 := abs_sub (kcut K ft b q + (M.y b + M.r q.2 * q.1 - kcut K M.cfun b q) *
            kcut K fa b q + M.lam b * (kcut K f (!b) q - kcut K f b q))
            ((M.ρ - M.r q.2 + kcut K M.cderiv b q) * kcut K f b q)
          have e2 := abs_add_le (kcut K ft b q + (M.y b + M.r q.2 * q.1 - kcut K M.cfun b q) *
            kcut K fa b q) (M.lam b * (kcut K f (!b) q - kcut K f b q))
          have e3 := abs_add_le (kcut K ft b q)
            ((M.y b + M.r q.2 * q.1 - kcut K M.cfun b q) * kcut K fa b q)
          rw [abs_mul] at e1 e3
          rw [abs_mul, abs_of_nonneg hlam.1] at e2
          linarith
      _ ≤ Bt + (M.y true + M.rhat * A + Bc) * Ba + max (M.lam true) (M.lam false) * (2 * Bf) +
          (|M.ρ| + M.rhat + Bd) * Bf := by
          have hS0 : 0 ≤ M.y true + M.rhat * A + Bc := by
            have := M.y_nonneg true; have := M.rhat_nonneg; positivity
          have hX0 : 0 ≤ |M.ρ| + M.rhat + Bd := by have := M.rhat_nonneg; positivity
          have t1 := mul_le_mul hs h2 (abs_nonneg _) hS0
          have t2 := mul_le_mul hlam.2 hd (abs_nonneg _) (le_max_of_le_left (M.hlam true).le)
          have t3 := mul_le_mul hx h3 (abs_nonneg _) hX0
          linarith
  · have hk : ∀ (g : Bool → ℝ → ℝ → ℝ) (i : Bool), kcut K g i q = 0 := fun g i => by
      unfold kcut; rw [indicator_of_notMem hq]
    unfold genK
    rw [hk ft b, hk fa b, hk f (!b), hk f b]
    simp only [mul_zero, add_zero, sub_self, abs_zero]
    have hS0 : 0 ≤ M.y true + M.rhat * A + Bc := by
      have := M.y_nonneg true; have := M.rhat_nonneg; positivity
    have hX0 : 0 ≤ |M.ρ| + M.rhat + Bd := by have := M.rhat_nonneg; positivity
    have hL0 : 0 ≤ max (M.lam true) (M.lam false) := le_max_of_le_left (M.hlam true).le
    have := mul_nonneg hS0 hBa0
    have := mul_nonneg hX0 hBf0
    have := mul_nonneg hL0 (mul_nonneg zero_le_two hBf0)
    linarith

/-! ## Facts along a good path -/

section Pieces

variable {δ σ1 Dm : ℝ} {K : Set (ℝ × ℝ)} {f fa ft : Bool → ℝ → ℝ → ℝ}

lemma measurable_xip_path (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (ω : Path) :
    Measurable fun u => M.xip t a j c u ω :=
  (measurable_xipD (M := M) (t := t) (a := a) (j := j) hc hcd).of_uncurry_right

/-- Along a good path: wealth is continuous on `[0, σ₁]`, the state stays in
`K = [δ, Ā] × [t, t + σ₂]` up to `θ = hit δ σ₁`, `ξ` is integrable there and the discount factor
is at most `exp ((|ρ| + r̂ + B_d) σ₁)`. -/
lemma path_facts15 (ht : t ∈ Ico 0 M.T) (hc : IsPlan c) {σ2 : ℝ}
    (hδa : δ < a) (hσ1 : σ1 ∈ Ico 0 (M.T - t)) (hσ12 : σ1 ≤ σ2)
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) {Bd : ℝ}
    (hBd0 : 0 ≤ Bd)
    (hBd : ∀ i, ∀ q ∈ Icc δ (M.Abar a) ×ˢ Icc t (t + σ2), |M.cderiv i q.1 q.2| ≤ Bd)
    {ω : Path} (hg : M.GoodPath t a j c ω) :
    ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ1) ∧
      (∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω),
        (M.Xp t a j c u ω, t + u) ∈ Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) ∧
      IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0 (M.hit t a j c δ σ1 ω) ∧
      ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω),
        M.Dsc t a j c u ω ≤ exp ((|M.ρ| + M.rhat + Bd) * σ1) := by
  have hH : 0 ≤ M.T - t := hσ1.1.trans hσ1.2.le
  have hθm := hit_mem (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) hσ1.1 ω
  have hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ1) :=
    (continuousOn_Xp (M := M) (t := t) (a := a) (j := j) hH hg.int).mono
      (Icc_subset_Icc le_rfl hσ1.2.le)
  have hKp : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω),
      (M.Xp t a j c u ω, t + u) ∈ Icc δ (M.Abar a) ×ˢ Icc t (t + σ2) := fun u hu => by
    have hu1 : u ≤ M.T - t := by linarith [hu.2, hθm.2, hσ1.2]
    refine ⟨⟨le_Xp_of_le_hit hσ1.1 hδa hcont hu,
      Xp_le_Abar ht.1 hc.nonneg hg.int ⟨hu.1, hu1⟩⟩, ?_, ?_⟩
    · linarith [hu.1]
    · linarith [hu.2, hθm.2]
  have hB0 : 0 ≤ |M.ρ| + M.rhat + Bd := by have := M.rhat_nonneg; positivity
  have hxb : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω), |M.xip t a j c u ω| ≤ |M.ρ| + M.rhat + Bd :=
    fun u hu => by
      have hq := hKp u hu
      have hind : |M.Dom.indicator (fun q => M.cderiv (state j u ω) q.1 q.2)
          (M.Xp t a j c u ω, t + u)| ≤ Bd := by
        by_cases hD : (M.Xp t a j c u ω, t + u) ∈ M.Dom
        · rw [indicator_of_mem hD]; exact hBd _ _ hq
        · rw [indicator_of_notMem hD, abs_zero]; exact hBd0
      have h1 := abs_add_le (M.ρ - M.r (t + u))
        (M.Dom.indicator (fun q => M.cderiv (state j u ω) q.1 q.2) (M.Xp t a j c u ω, t + u))
      have h2 := abs_sub M.ρ (M.r (t + u))
      have h3 := M.abs_r_le (t + u)
      have e : M.xip t a j c u ω = M.ρ - M.r (t + u) +
          M.Dom.indicator (fun q => M.cderiv (state j u ω) q.1 q.2) (M.Xp t a j c u ω, t + u) :=
        rfl
      rw [e]
      linarith
  have hxI : IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0
      (M.hit t a j c δ σ1 ω) := by
    refine (intervalIntegrable_const (c := |M.ρ| + M.rhat + Bd)).mono_fun
      (measurable_xip_path hc.meas hcd ω).aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le hθm.1] at hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0]
    exact hxb u ⟨hu.1.le, hu.2⟩
  refine ⟨hcont, hKp, hxI, fun u hu => ?_⟩
  have hb : ‖∫ v in (0:ℝ)..u, M.xip t a j c v ω‖ ≤ (|M.ρ| + M.rhat + Bd) * |u - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => by
      rw [uIoc_of_le hu.1] at hv
      rw [Real.norm_eq_abs]; exact hxb v ⟨hv.1.le, hv.2.trans hu.2⟩
  rw [sub_zero, abs_of_nonneg hu.1, Real.norm_eq_abs] at hb
  have hu1 : (|M.ρ| + M.rhat + Bd) * u ≤ (|M.ρ| + M.rhat + Bd) * σ1 :=
    mul_le_mul_of_nonneg_left (hu.2.trans hθm.2) hB0
  have e : M.Dsc t a j c u ω = exp (-∫ v in (0:ℝ)..u, M.xip t a j c v ω) := rfl
  rw [e]
  exact exp_le_exp.mpr (by linarith [neg_abs_le (∫ v in (0:ℝ)..u, M.xip t a j c v ω)])

/-- `f` is Lipschitz on `[δ, A] × [t, t + σ₂]` when its derivative is bounded there. -/
lemma lipschitz_box15 (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) {A σ2 Ba Bt : ℝ}
    (hδ : 0 < δ) (hσ2 : 0 < σ2) (hσ2T : t + σ2 < M.T) (hBa0 : 0 ≤ Ba) (hBt0 : 0 ≤ Bt)
    (hfc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => f i q.1 q.2) (Icc δ A ×ˢ Icc t (t + σ2)))
    (hfd : ∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    (hBa : ∀ i, ∀ q ∈ Icc δ A ×ˢ Icc t (t + σ2), |fa i q.1 q.2| ≤ Ba)
    (hBt : ∀ i, ∀ q ∈ Icc δ A ×ˢ Icc t (t + σ2), |ft i q.1 q.2| ≤ Bt) (b : Bool) :
    LipschitzOnWith (Real.toNNReal (Ba + Bt)) (fun q : ℝ × ℝ => f b q.1 q.2)
      (Icc δ A ×ˢ Icc t (t + σ2)) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
  rw [Real.coe_toNNReal _ (add_nonneg hBa0 hBt0)]
  refine dist_le_of_box (g' := fun q => fa b q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ft b q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (by linarith : t < t + σ2)
    (fun q hq => hfd b q ?_) (fun q hq => ?_) (hfc b) hp hq
  · refine ⟨?_, by linarith [ht.1, hq.2.1], by linarith [hq.2.2]⟩
    change M.abar < q.1; rw [habar]; exact lt_of_lt_of_le hδ hq.1.1
  · have hqK : q ∈ Icc δ A ×ˢ Icc t (t + σ2) := ⟨hq.1, hq.2.1.le, hq.2.2⟩
    calc ‖fa b q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ft b q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ ‖fa b q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
          ‖ft b q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ ≤ |fa b q.1 q.2| * 1 + |ft b q.1 q.2| * 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
            (abs_nonneg _)) (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
            (abs_nonneg _))
      _ ≤ Ba + Bt := by
          rw [mul_one, mul_one]; exact add_le_add (hBa b q hqK) (hBt b q hqK)

/-! ## The stopped, truncated processes -/

/-- `1{(u, ω) ∈ stopSet}`, which along a continuous path is `1{u ≤ hit δ σ₁}`. -/
noncomputable def sInd (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 u : ℝ)
    (ω : Path) : ℝ :=
  (M.stopSet t a j c δ σ1).indicator (fun _ => (1 : ℝ)) (u, ω)

lemma sInd_eq (hσ1 : 0 ≤ σ1) {ω : Path}
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ1)) (u : ℝ) :
    M.sInd t a j c δ σ1 u ω = if u ≤ M.hit t a j c δ σ1 ω then 1 else 0 := by
  unfold sInd
  by_cases h : u ≤ M.hit t a j c δ σ1 ω
  · simp only [h, ↓reduceIte]
    rw [indicator_of_mem ((mem_stopSet_iff hσ1 hcont u).mpr h)]
  · simp only [h, ↓reduceIte]
    rw [indicator_of_notMem (fun hm => h ((mem_stopSet_iff hσ1 hcont u).mp hm))]

lemma measurable_sInd (hc : Measurable (Function.uncurry c)) :
    Measurable (Function.uncurry fun u ω => M.sInd t a j c δ σ1 u ω) :=
  measurable_const.indicator (measurableSet_stopSet hc δ σ1)

lemma abs_sInd_le (u : ℝ) (ω : Path) : |M.sInd t a j c δ σ1 u ω| ≤ 1 := by
  unfold sInd
  by_cases h : (u, ω) ∈ M.stopSet t a j c δ σ1
  · rw [indicator_of_mem h, abs_one]
  · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one

lemma sInd_sameBefore (hc : IsPlan c) {s : ℝ} {ω ω' : Path} (hω : Nice ω) (hω' : Nice ω')
    (h : SameBefore s ω ω') : M.sInd t a j c δ σ1 s ω = M.sInd t a j c δ σ1 s ω' := by
  unfold sInd
  by_cases hm : (s, ω) ∈ M.stopSet t a j c δ σ1
  · rw [indicator_of_mem hm, indicator_of_mem ((stopSet_sameBefore hc hω hω' h).mp hm)]
  · rw [indicator_of_notMem hm,
      indicator_of_notMem (fun hm' => hm ((stopSet_sameBefore hc hω hω' h).mpr hm'))]

/-- The discount factor capped at `Dm`. -/
noncomputable def DscC (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (Dm u : ℝ)
    (ω : Path) : ℝ :=
  min (M.Dsc t a j c u ω) Dm

lemma measurable_DscC (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) :
    Measurable (Function.uncurry fun u ω => M.DscC t a j c Dm u ω) :=
  (measurable_DscD hc hcd).min measurable_const

lemma abs_DscC_le (hDm : 0 ≤ Dm) (u : ℝ) (ω : Path) : |M.DscC t a j c Dm u ω| ≤ Dm := by
  unfold DscC
  rw [abs_of_nonneg (le_min (Dsc_pos _ _).le hDm)]
  exact min_le_right _ _

lemma DscC_sameBefore (hc : IsPlan c) {s : ℝ} (hs : 0 < s) {ω ω' : Path} (hω : Nice ω)
    (hω' : Nice ω') (h : SameBefore s ω ω') :
    M.DscC t a j c Dm s ω = M.DscC t a j c Dm s ω' := by
  unfold DscC; rw [Dsc_sameBefore hc hs hω hω' h]

/-- **The jump process**, cut off at the stopping time and truncated: the jump of the discounted
`f` at a switch at date `u` after `k` switches. -/
noncomputable def gJ (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 Dm : ℝ)
    (K : Set (ℝ × ℝ)) (f : Bool → ℝ → ℝ → ℝ) (k : ℕ) (u : ℝ) (ω : Path) : ℝ :=
  M.sInd t a j c δ σ1 u ω * (M.DscC t a j c Dm u ω *
    (kcut K f (!xor j k.bodd) (M.Xp t a j c u ω, t + u) -
      kcut K f (xor j k.bodd) (M.Xp t a j c u ω, t + u)))

lemma measurable_gJ (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K) (k : ℕ) :
    Measurable (Function.uncurry (M.gJ t a j c δ σ1 Dm K f k)) := by
  have hpath : Measurable fun p : ℝ × Path => ((M.Xp t a j c p.1 p.2, t + p.1) : ℝ × ℝ) :=
    (measurable_Xp hc).prodMk (measurable_const.add measurable_fst)
  have h : Measurable fun p : ℝ × Path => M.sInd t a j c δ σ1 p.1 p.2 *
      (M.DscC t a j c Dm p.1 p.2 * (kcut K f (!xor j k.bodd) (M.Xp t a j c p.1 p.2, t + p.1) -
        kcut K f (xor j k.bodd) (M.Xp t a j c p.1 p.2, t + p.1))) :=
    (measurable_sInd hc).mul ((measurable_DscC hc hcd).mul
      (((measurable_kcut hK hf _).comp hpath).sub ((measurable_kcut hK hf _).comp hpath)))
  exact h

lemma abs_gJ_le (hDm : 0 ≤ Dm) {Bf : ℝ} (hBf0 : 0 ≤ Bf)
    (hBf : ∀ b, ∀ q ∈ K, |f b q.1 q.2| ≤ Bf) (k : ℕ) (u : ℝ) (ω : Path) :
    |M.gJ t a j c δ σ1 Dm K f k u ω| ≤ Dm * (2 * Bf) := by
  unfold gJ
  have h1 := abs_sInd_le (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ) (σ1 := σ1) u ω
  have h2 := abs_DscC_le (M := M) (t := t) (a := a) (j := j) (c := c) hDm u ω
  have h3 := abs_kcut_le hBf0 hBf (!xor j k.bodd) (M.Xp t a j c u ω, t + u)
  have h4 := abs_kcut_le hBf0 hBf (xor j k.bodd) (M.Xp t a j c u ω, t + u)
  have h5 : |kcut K f (!xor j k.bodd) (M.Xp t a j c u ω, t + u) -
      kcut K f (xor j k.bodd) (M.Xp t a j c u ω, t + u)| ≤ 2 * Bf := by
    have := abs_sub (kcut K f (!xor j k.bodd) (M.Xp t a j c u ω, t + u))
      (kcut K f (xor j k.bodd) (M.Xp t a j c u ω, t + u))
    linarith
  rw [abs_mul, abs_mul]
  calc _ ≤ 1 * (Dm * (2 * Bf)) :=
        mul_le_mul h1 (mul_le_mul h2 h5 (abs_nonneg _) hDm) (by positivity) zero_le_one
    _ = Dm * (2 * Bf) := one_mul _

lemma predProcR_gJ (hc : IsPlan c) (k : ℕ) :
    PredProcR fun s ω => M.gJ t a j c δ σ1 Dm K f k s ω := fun s hs ω ω' hω hω' h => by
  simp only [gJ]
  rw [sInd_sameBefore hc hω hω' h, DscC_sameBefore hc hs hω hω' h,
    Xp_sameBefore hc hs.le le_rfl hω hω' h]

/-- The discounted generator, cut off at the stopping time and truncated. -/
noncomputable def igInt (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 Dm : ℝ)
    (K : Set (ℝ × ℝ)) (f fa ft : Bool → ℝ → ℝ → ℝ) (u : ℝ) (ω : Path) : ℝ :=
  M.sInd t a j c δ σ1 u ω *
    (M.DscC t a j c Dm u ω * M.genK K f fa ft (state j u ω) (M.Xp t a j c u ω, t + u))

/-- The integral of the discounted generator up to the stopping time, truncated. -/
noncomputable def IGc (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 Dm : ℝ)
    (K : Set (ℝ × ℝ)) (f fa ft : Bool → ℝ → ℝ → ℝ) (ω : Path) : ℝ :=
  ∫ u in (0:ℝ)..σ1, M.igInt t a j c δ σ1 Dm K f fa ft u ω

/-- The compensator integrand: the switching rate times the jump process. -/
noncomputable def ilInt (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 Dm : ℝ)
    (K : Set (ℝ × ℝ)) (f : Bool → ℝ → ℝ → ℝ) (u : ℝ) (ω : Path) : ℝ :=
  M.lam (state j u ω) * M.gJ t a j c δ σ1 Dm K f (njumps u ω) u ω

/-- The compensator of the jumps up to the stopping time, truncated. -/
noncomputable def ILc (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 Dm : ℝ)
    (K : Set (ℝ × ℝ)) (f : Bool → ℝ → ℝ → ℝ) (ω : Path) : ℝ :=
  ∫ u in (0:ℝ)..σ1, M.ilInt t a j c δ σ1 Dm K f u ω

/-- The jumps up to the stopping time, truncated. -/
noncomputable def JSc (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) (δ σ1 Dm : ℝ)
    (K : Set (ℝ × ℝ)) (f : Bool → ℝ → ℝ → ℝ) (ω : Path) : ℝ :=
  ∑ k ∈ Finset.range (njumps σ1 ω), M.gJ t a j c δ σ1 Dm K f k (jt (k + 1) ω) ω

lemma measurable_genPath (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hfa : ∀ b, ContinuousOn (fun q : ℝ × ℝ => fa b q.1 q.2) K)
    (hft : ∀ b, ContinuousOn (fun q : ℝ × ℝ => ft b q.1 q.2) K)
    (hcc : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cfun b q.1 q.2) K)
    (hcdK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cderiv b q.1 q.2) K) :
    Measurable (Function.uncurry fun u ω => M.DscC t a j c Dm u ω *
      M.genK K f fa ft (state j u ω) (M.Xp t a j c u ω, t + u)) := by
  have hpath : Measurable fun p : ℝ × Path => ((M.Xp t a j c p.1 p.2, t + p.1) : ℝ × ℝ) :=
    (measurable_Xp hc).prodMk (measurable_const.add measurable_fst)
  have hG : Measurable fun p : ℝ × Path =>
      M.genK K f fa ft (state j p.1 p.2) (M.Xp t a j c p.1 p.2, t + p.1) :=
    measurable_bool_dep (f := fun b (p : ℝ × Path) =>
      M.genK K f fa ft b (M.Xp t a j c p.1 p.2, t + p.1)) (measurable_state j)
      (fun b => (measurable_genK hK hf hfa hft hcc hcdK b).comp hpath)
  exact (measurable_DscC hc hcd).mul hG

lemma measurable_jumpPath (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K) :
    Measurable (Function.uncurry fun u ω => M.lam (state j u ω) * (M.DscC t a j c Dm u ω *
      (kcut K f (!state j u ω) (M.Xp t a j c u ω, t + u) -
        kcut K f (state j u ω) (M.Xp t a j c u ω, t + u)))) := by
  have hpath : Measurable fun p : ℝ × Path => ((M.Xp t a j c p.1 p.2, t + p.1) : ℝ × ℝ) :=
    (measurable_Xp hc).prodMk (measurable_const.add measurable_fst)
  have h1 : Measurable fun p : ℝ × Path =>
      kcut K f (!state j p.1 p.2) (M.Xp t a j c p.1 p.2, t + p.1) :=
    measurable_bool_dep (f := fun b (p : ℝ × Path) => kcut K f b (M.Xp t a j c p.1 p.2, t + p.1))
      ((measurable_from_top (f := fun b : Bool => !b)).comp (measurable_state j))
      (fun b => (measurable_kcut hK hf b).comp hpath)
  have h2 : Measurable fun p : ℝ × Path =>
      kcut K f (state j p.1 p.2) (M.Xp t a j c p.1 p.2, t + p.1) :=
    measurable_bool_dep (f := fun b (p : ℝ × Path) => kcut K f b (M.Xp t a j c p.1 p.2, t + p.1))
      (measurable_state j) (fun b => (measurable_kcut hK hf b).comp hpath)
  have hl : Measurable fun p : ℝ × Path => M.lam (state j p.1 p.2) :=
    (measurable_from_top (f := M.lam)).comp (measurable_state j)
  exact hl.mul ((measurable_DscC hc hcd).mul (h1.sub h2))

lemma measurable_intervalIntegral_fixed {F : ℝ → Path → ℝ}
    (hF : Measurable (Function.uncurry F)) (σ : ℝ) :
    Measurable fun ω => ∫ u in (0:ℝ)..σ, F u ω := by
  have h := measurable_intervalIntegral_param hF
  have h2 : Measurable fun ω : Path => ((σ, ω) : ℝ × Path) := measurable_prodMk_left
  have h3 := h.comp h2
  exact h3

lemma measurable_njumps_comp {g : ℕ → ℝ → Path → ℝ}
    (hg : ∀ k, Measurable (Function.uncurry (g k))) :
    Measurable (Function.uncurry fun u ω => g (njumps u ω) u ω) := by
  have h : Measurable fun q : ℕ × (ℝ × Path) => g q.1 q.2.1 q.2.2 :=
    measurable_from_prod_countable_right fun k => hg k
  exact h.comp (measurable_njumps.prodMk measurable_id)

lemma measurable_igInt (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hfa : ∀ b, ContinuousOn (fun q : ℝ × ℝ => fa b q.1 q.2) K)
    (hft : ∀ b, ContinuousOn (fun q : ℝ × ℝ => ft b q.1 q.2) K)
    (hcc : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cfun b q.1 q.2) K)
    (hcdK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cderiv b q.1 q.2) K) :
    Measurable (Function.uncurry (M.igInt t a j c δ σ1 Dm K f fa ft)) := by
  have h : Measurable fun p : ℝ × Path => M.sInd t a j c δ σ1 p.1 p.2 *
      (M.DscC t a j c Dm p.1 p.2 *
        M.genK K f fa ft (state j p.1 p.2) (M.Xp t a j c p.1 p.2, t + p.1)) :=
    (measurable_sInd hc).mul (measurable_genPath hc hcd hK hf hfa hft hcc hcdK)
  exact h

lemma measurable_ilInt (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K) :
    Measurable (Function.uncurry (M.ilInt t a j c δ σ1 Dm K f)) := by
  have hgN := measurable_njumps_comp (g := M.gJ t a j c δ σ1 Dm K f)
    (fun k => measurable_gJ hc hcd hK hf k)
  have h : Measurable fun p : ℝ × Path => M.lam (state j p.1 p.2) *
      M.gJ t a j c δ σ1 Dm K f (njumps p.1 p.2) p.1 p.2 :=
    ((measurable_from_top (f := M.lam)).comp (measurable_state j)).mul hgN
  exact h

lemma measurable_IGc (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hfa : ∀ b, ContinuousOn (fun q : ℝ × ℝ => fa b q.1 q.2) K)
    (hft : ∀ b, ContinuousOn (fun q : ℝ × ℝ => ft b q.1 q.2) K)
    (hcc : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cfun b q.1 q.2) K)
    (hcdK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cderiv b q.1 q.2) K) :
    Measurable (M.IGc t a j c δ σ1 Dm K f fa ft) :=
  measurable_intervalIntegral_fixed (measurable_igInt hc hcd hK hf hfa hft hcc hcdK) σ1

lemma measurable_ILc (hc : Measurable (Function.uncurry c))
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom) (hK : MeasurableSet K)
    (hf : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K) :
    Measurable (M.ILc t a j c δ σ1 Dm K f) :=
  measurable_intervalIntegral_fixed (measurable_ilInt hc hcd hK hf) σ1

set_option maxHeartbeats 1000000 in
-- the identities along one path combine many rewrites
/-- **The identities along a good path.** With `θ = hit δ σ₁`: the discounted generator is
integrable on `[0, θ]`, its integral there is the truncated `IGc`, and the stopped value of the
discounted `f` is `f_j(a, t) + IGc - ILc + JSc`. -/
lemma identities15 (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (hc : IsPlan c) (hδ : 0 < δ)
    (hσ1 : σ1 ∈ Ico 0 (M.T - t)) (hK : MeasurableSet K)
    (hcdDom : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom)
    (hfK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hfaK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => fa b q.1 q.2) K)
    (hftK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => ft b q.1 q.2) K)
    (hccK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cfun b q.1 q.2) K)
    (hcdK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => M.cderiv b q.1 q.2) K)
    {A Bf Ba Bt Bc Bd : ℝ} (hKA : ∀ q ∈ K, |q.1| ≤ A) (hA0 : 0 ≤ A) (hBf0 : 0 ≤ Bf)
    (hBa0 : 0 ≤ Ba) (hBt0 : 0 ≤ Bt) (hBc0 : 0 ≤ Bc) (hBd0 : 0 ≤ Bd) (hDm0 : 0 ≤ Dm)
    (hBf : ∀ b, ∀ q ∈ K, |f b q.1 q.2| ≤ Bf) (hBa : ∀ b, ∀ q ∈ K, |fa b q.1 q.2| ≤ Ba)
    (hBt : ∀ b, ∀ q ∈ K, |ft b q.1 q.2| ≤ Bt) (hBc : ∀ b, ∀ q ∈ K, |M.cfun b q.1 q.2| ≤ Bc)
    (hBd : ∀ b, ∀ q ∈ K, |M.cderiv b q.1 q.2| ≤ Bd)
    (hfd : ∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q)
    {L : ℝ≥0} (hLip : ∀ b, LipschitzOnWith L (fun q : ℝ × ℝ => f b q.1 q.2) K)
    {ω : Path} (hg : M.GoodPath t a j c ω)
    (hcont : ContinuousOn (fun u => M.Xp t a j c u ω) (Icc 0 σ1))
    (hKp : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω), (M.Xp t a j c u ω, t + u) ∈ K)
    (hξ : IntervalIntegrable (fun u => M.xip t a j c u ω) volume 0 (M.hit t a j c δ σ1 ω))
    (hDle : ∀ u ∈ Icc 0 (M.hit t a j c δ σ1 ω), M.Dsc t a j c u ω ≤ Dm) :
    IntervalIntegrable (fun σ => M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω)
        volume 0 (M.hit t a j c δ σ1 ω) ∧
      (∫ σ in (0:ℝ)..(M.hit t a j c δ σ1 ω),
        M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) =
          M.IGc t a j c δ σ1 Dm K f fa ft ω ∧
      M.Dsc t a j c (M.hit t a j c δ σ1 ω) ω * M.along t a j c f (M.hit t a j c δ σ1 ω) ω =
        f j a t + M.IGc t a j c δ σ1 Dm K f fa ft ω - M.ILc t a j c δ σ1 Dm K f ω +
          M.JSc t a j c δ σ1 Dm K f ω := by
  set θ := M.hit t a j c δ σ1 ω with hθ
  have hθm : θ ∈ Icc 0 σ1 := hit_mem hσ1.1 ω
  have hsubθ : uIcc (0:ℝ) θ ⊆ uIcc 0 σ1 := by
    rw [uIcc_of_le hθm.1, uIcc_of_le hσ1.1]; exact Icc_subset_Icc le_rfl hθm.2
  have hsI : ∀ u, M.sInd t a j c δ σ1 u ω = if u ≤ θ then 1 else 0 := sInd_eq hσ1.1 hcont
  -- the integrands without the stopping indicator
  set G : ℝ → ℝ := fun u => M.DscC t a j c Dm u ω *
    M.genK K f fa ft (state j u ω) (M.Xp t a j c u ω, t + u) with hGdef
  set J : ℝ → ℝ := fun u => M.lam (state j u ω) * (M.DscC t a j c Dm u ω *
    (kcut K f (!state j u ω) (M.Xp t a j c u ω, t + u) -
      kcut K f (state j u ω) (M.Xp t a j c u ω, t + u))) with hJdef
  have hGm : Measurable G :=
    (measurable_genPath hc.meas hcdDom hK hfK hfaK hftK hccK hcdK).of_uncurry_right
  have hJm : Measurable J := (measurable_jumpPath hc.meas hcdDom hK hfK).of_uncurry_right
  have hGb : ∀ u, |G u| ≤ Dm * (Bt + (M.y true + M.rhat * A + Bc) * Ba +
      max (M.lam true) (M.lam false) * (2 * Bf) + (|M.ρ| + M.rhat + Bd) * Bf) := fun u => by
    simp only [hGdef]
    rw [abs_mul]
    exact mul_le_mul (abs_DscC_le hDm0 u ω)
      (abs_genK_le hKA hBf0 hBa0 hBt0 hBc0 hBd0 hA0 hBf hBa hBt hBc hBd _ _) (abs_nonneg _) hDm0
  have hJb : ∀ u, |J u| ≤ max (M.lam true) (M.lam false) * (Dm * (2 * Bf)) := fun u => by
    simp only [hJdef]
    have h1 := M.lam_bounds (state j u ω)
    have h3 := abs_kcut_le hBf0 hBf (!state j u ω) (M.Xp t a j c u ω, t + u)
    have h4 := abs_kcut_le hBf0 hBf (state j u ω) (M.Xp t a j c u ω, t + u)
    have h5 : |kcut K f (!state j u ω) (M.Xp t a j c u ω, t + u) -
        kcut K f (state j u ω) (M.Xp t a j c u ω, t + u)| ≤ 2 * Bf := by
      have := abs_sub (kcut K f (!state j u ω) (M.Xp t a j c u ω, t + u))
        (kcut K f (state j u ω) (M.Xp t a j c u ω, t + u))
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg h1.1]
    exact mul_le_mul h1.2 (mul_le_mul (abs_DscC_le hDm0 u ω) h5 (abs_nonneg _) hDm0)
      (by positivity) (h1.1.trans h1.2)
  have hGI : IntervalIntegrable G volume 0 σ1 := intervalIntegrable_of_bdd hGm hGb 0 σ1
  have hJI : IntervalIntegrable J volume 0 σ1 := intervalIntegrable_of_bdd hJm hJb 0 σ1
  -- on `[0, θ]` the truncated integrands are the true ones
  have hGeq : ∀ u ∈ Icc 0 θ,
      G u = M.Dsc t a j c u ω * M.along t a j c (M.gen f fa ft) u ω := fun u hu => by
    simp only [hGdef, DscC, min_eq_left (hDle u hu), genK_of_mem (hKp u hu), along]
  have hJeq : ∀ u ∈ Icc 0 θ, J u = M.lam (state j u ω) * (M.Dsc t a j c u ω *
      (f (!state j u ω) (M.Xp t a j c u ω) (t + u) -
        f (state j u ω) (M.Xp t a j c u ω) (t + u))) := fun u hu => by
    simp only [hJdef, DscC, min_eq_left (hDle u hu), kcut_of_mem (hKp u hu)]
  have hIcc : ∀ u ∈ uIcc (0:ℝ) θ, u ∈ Icc 0 θ := fun u hu => by rwa [uIcc_of_le hθm.1] at hu
  -- (i)
  have hi : IntervalIntegrable (fun σ => M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω)
      volume 0 θ :=
    (hGI.mono_set hsubθ).congr fun u hu => hGeq u (hIcc u (uIoc_subset_uIcc hu))
  -- (ii)
  have hIGc : M.IGc t a j c δ σ1 Dm K f fa ft ω = ∫ u in (0:ℝ)..θ, G u := by
    rw [← integral_stop hθm hGI]
    unfold IGc igInt
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [hsI u]
    split_ifs <;> simp [hGdef]
  have hii : (∫ σ in (0:ℝ)..θ, M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) =
      M.IGc t a j c δ σ1 Dm K f fa ft ω := by
    rw [hIGc]
    exact intervalIntegral.integral_congr fun u hu => (hGeq u (hIcc u hu)).symm
  refine ⟨hi, hii, ?_⟩
  -- the compensator integral
  have hILc : M.ILc t a j c δ σ1 Dm K f ω = ∫ u in (0:ℝ)..θ, M.lam (state j u ω) *
      (M.Dsc t a j c u ω * (f (!state j u ω) (M.Xp t a j c u ω) (t + u) -
        f (state j u ω) (M.Xp t a j c u ω) (t + u))) := by
    have h1 : M.ILc t a j c δ σ1 Dm K f ω = ∫ u in (0:ℝ)..θ, J u := by
      rw [← integral_stop hθm hJI]
      unfold ILc ilInt gJ
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hsI u]
      split_ifs <;> simp [hJdef, state]
    rw [h1]
    exact intervalIntegral.integral_congr fun u hu => hJeq u (hIcc u hu)
  have hJθ : IntervalIntegrable (fun u => M.lam (state j u ω) * (M.Dsc t a j c u ω *
      (f (!state j u ω) (M.Xp t a j c u ω) (t + u) -
        f (state j u ω) (M.Xp t a j c u ω) (t + u)))) volume 0 θ :=
    (hJI.mono_set hsubθ).congr fun u hu => hJeq u (hIcc u (uIoc_subset_uIcc hu))
  -- the jumps
  have hJS : M.JSc t a j c δ σ1 Dm K f ω =
      ∑ k ∈ Finset.range (njumps θ ω), M.pjump t a j c f k ω := by
    have hn := hg.nice
    have hsub : Finset.range (njumps θ ω) ⊆ Finset.range (njumps σ1 ω) := by
      intro k hk
      rw [Finset.mem_range] at hk ⊢
      exact (jt_succ_le_iff hn hσ1.1 k).mp (((jt_succ_le_iff hn hθm.1 k).mpr hk).trans hθm.2)
    unfold JSc
    rw [← Finset.sum_subset hsub ?_]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hτ := (jt_succ_le_iff hn hθm.1 k).mpr (Finset.mem_range.mp hk)
      have hmem : jt (k + 1) ω ∈ Icc 0 θ := ⟨jt_nonneg hn _, hτ⟩
      simp only [gJ, pjump, hsI, hτ, ↓reduceIte, one_mul, DscC, min_eq_left (hDle _ hmem),
        kcut_of_mem (hKp _ hmem)]
    · intro k _ hnk
      have hτ : ¬ jt (k + 1) ω ≤ θ := fun h =>
        hnk (Finset.mem_range.mpr ((jt_succ_le_iff hn hθm.1 k).mp h))
      simp only [gJ, hsI, hτ, ↓reduceIte, zero_mul]
  -- the pathwise identity and the split of the generator
  obtain ⟨hPI, hpath⟩ := pathwise15 habar ht hδ hσ1 hfd hLip hg hKp hξ
  have hsplit : (∫ σ in (0:ℝ)..θ, M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) =
      (∫ s in (0:ℝ)..θ, M.Dsc t a j c s ω * M.pdrift t a j c f fa ft s ω) +
        ∫ u in (0:ℝ)..θ, M.lam (state j u ω) * (M.Dsc t a j c u ω *
          (f (!state j u ω) (M.Xp t a j c u ω) (t + u) -
            f (state j u ω) (M.Xp t a j c u ω) (t + u))) := by
    rw [← intervalIntegral.integral_add hPI hJθ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [along, gen, pdrift]
    ring
  rw [hJS, hILc, ← hii, hsplit]
  linarith [hpath]

lemma abs_IGc_le (hσ1 : 0 ≤ σ1) (hDm0 : 0 ≤ Dm) {B : ℝ}
    (hB : ∀ b q, |M.genK K f fa ft b q| ≤ B) (ω : Path) :
    |M.IGc t a j c δ σ1 Dm K f fa ft ω| ≤ Dm * B * σ1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ1)
    (f := fun u => M.igInt t a j c δ σ1 Dm K f fa ft u ω) (C := Dm * B) fun u _ => by
      rw [Real.norm_eq_abs]
      unfold igInt
      rw [abs_mul, abs_mul]
      have h1 := abs_sInd_le (M := M) (t := t) (a := a) (j := j) (c := c) (δ := δ)
        (σ1 := σ1) u ω
      have h2 := abs_DscC_le (M := M) (t := t) (a := a) (j := j) (c := c) hDm0 u ω
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB true (0, 0))
      calc _ ≤ 1 * (Dm * B) :=
            mul_le_mul h1 (mul_le_mul h2 (hB _ _) (abs_nonneg _) hDm0) (by positivity)
              zero_le_one
        _ = Dm * B := one_mul _
  rw [sub_zero, abs_of_nonneg hσ1, Real.norm_eq_abs] at h
  exact h

lemma abs_ILc_le (hσ1 : 0 ≤ σ1) (hDm0 : 0 ≤ Dm) {Bf : ℝ} (hBf0 : 0 ≤ Bf)
    (hBf : ∀ b, ∀ q ∈ K, |f b q.1 q.2| ≤ Bf) (ω : Path) :
    |M.ILc t a j c δ σ1 Dm K f ω| ≤ max (M.lam true) (M.lam false) * (Dm * (2 * Bf)) * σ1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ1)
    (f := fun u => M.ilInt t a j c δ σ1 Dm K f u ω)
    (C := max (M.lam true) (M.lam false) * (Dm * (2 * Bf))) fun u _ => by
      rw [Real.norm_eq_abs]
      unfold ilInt
      have h1 := M.lam_bounds (state j u ω)
      rw [abs_mul, abs_of_nonneg h1.1]
      exact mul_le_mul h1.2 (abs_gJ_le hDm0 hBf0 hBf _ u ω) (abs_nonneg _) (h1.1.trans h1.2)
  rw [sub_zero, abs_of_nonneg hσ1, Real.norm_eq_abs] at h
  exact h

/-- **The compensator for the truncated jumps**: `E JSc = E ILc`, and `JSc` is integrable. -/
lemma compensator15 (hc : IsPlan c) (hσ1 : 0 ≤ σ1)
    (hcdDom : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom)
    (hK : MeasurableSet K) (hfK : ∀ b, ContinuousOn (fun q : ℝ × ℝ => f b q.1 q.2) K)
    (hDm0 : 0 ≤ Dm) {Bf : ℝ} (hBf0 : 0 ≤ Bf) (hBf : ∀ b, ∀ q ∈ K, |f b q.1 q.2| ≤ Bf) :
    Integrable (M.JSc t a j c δ σ1 Dm K f) (M.P j) ∧
      ∫ ω, M.JSc t a j c δ σ1 Dm K f ω ∂(M.P j) = ∫ ω, M.ILc t a j c δ σ1 Dm K f ω ∂(M.P j) := by
  have hgm : ∀ k, Measurable (Function.uncurry fun s (p : IState × Path) =>
      M.gJ t a j c δ σ1 Dm K f k s p.2) := fun k => by
    have hp : Measurable fun q : ℝ × (IState × Path) => ((q.1, q.2.2) : ℝ × Path) :=
      measurable_fst.prodMk measurable_snd.snd
    have h := (measurable_gJ (δ := δ) (σ1 := σ1) (Dm := Dm) (M := M) (t := t) (a := a) (j := j)
      hc.meas hcdDom hK hfK k).comp hp
    exact h
  have hcomp := M.comp_pop_real (Measure.dirac ((a, j) : IState)) hσ1
    (g := fun k s (p : IState × Path) => M.gJ t a j c δ σ1 Dm K f k s p.2) hgm
    (C := Dm * (2 * Bf)) (fun k s p => abs_gJ_le hDm0 hBf0 hBf k s p.2)
    (fun k _ => predProcR_gJ hc k)
  rw [popP_dirac] at hcomp
  obtain ⟨hJSi, hJSe⟩ := hcomp
  have hJ : Integrable (M.JSc t a j c δ σ1 Dm K f) (M.P j) := by
    have h := hJSi.comp_measurable (measurable_prodMk_left (m := inferInstance)
      (x := ((a, j) : IState)))
    exact h
  refine ⟨hJ, ?_⟩
  -- the right side is a measurable function of the household
  have hRm : Measurable fun p : IState × Path => ∫ s in (0:ℝ)..σ1,
      M.lam (state p.1.2 s p.2) * M.gJ t a j c δ σ1 Dm K f (njumps s p.2) s p.2 := by
    have hgN := measurable_njumps_comp (g := M.gJ t a j c δ σ1 Dm K f)
      (fun k => measurable_gJ hc.meas hcdDom hK hfK k)
    have h1 : Measurable fun q : ℝ × (IState × Path) =>
        M.gJ t a j c δ σ1 Dm K f (njumps q.1 q.2.2) q.1 q.2.2 := by
      have hp : Measurable fun q : ℝ × (IState × Path) => ((q.1, q.2.2) : ℝ × Path) :=
        measurable_fst.prodMk measurable_snd.snd
      have h := hgN.comp hp
      exact h
    have h2 : Measurable fun q : ℝ × (IState × Path) => M.lam (state q.2.1.2 q.1 q.2.2) :=
      (measurable_from_top (f := M.lam)).comp measurable_state_joint
    have h12 : Measurable (Function.uncurry fun s (p : IState × Path) =>
        M.lam (state p.1.2 s p.2) * M.gJ t a j c δ σ1 Dm K f (njumps s p.2) s p.2) :=
      h2.mul h1
    have h3 := measurable_intervalIntegral_param' h12
    have h4 : Measurable fun p : IState × Path => ((σ1, p) : ℝ × (IState × Path)) :=
      measurable_prodMk_left
    have h5 := h3.comp h4
    exact h5
  rw [integral_map measurable_prodMk_left.aemeasurable hJSi.aestronglyMeasurable,
    integral_map measurable_prodMk_left.aemeasurable hRm.aestronglyMeasurable] at hJSe
  exact hJSe

end Pieces

/-! ## Dynkin's formula -/

set_option maxHeartbeats 1000000 in
-- the assembly combines the pathwise identities, the compensator and the bounds
/-- **Dynkin's formula along the optimal path** (the step of the proof of Lemma 15, v13: "the
fundamental theorem of calculus between switches, plus the compensator of the income jumps,
stopped at `τ_δ ∧ T'`"). Let `c` be a feasible plan from `(a, j)` at date `t` that follows the
feedback rule above the limit, with `c_j` and `∂ₐ c_j` continuous on `(a̲, ∞) × [0, T)`. For every
`f` continuous on `(a̲, ∞) × [0, T)` with partial derivatives `fa`, `ft` continuous there and
Fréchet derivative `(fa, ft)` on `(a̲, ∞) × (0, T)`, Dynkin's formula holds along the path of `c`,
stopped when wealth first falls to `δ ∈ (0, a)` or at an elapsed time `σ₁ < T - t`. -/
theorem dynkinAt_of_feedback (habar : M.abar = 0) (ht : t ∈ Ico 0 M.T) (_ha : 0 < a)
    (hc : IsPlan c) (hf : M.Feasible t a j c)
    (hfeed : ∀ᵐ p ∂(M.meas j (M.T - t)), p.1 ∈ Ioo 0 (M.T - t) →
      M.abar < M.Xp t a j c p.1 p.2 →
        c p.1 p.2 = M.cfun (state j p.1 p.2) (M.Xp t a j c p.1 p.2) (t + p.1))
    (hcc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cfun i q.1 q.2) M.DomC)
    (hcd : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.DomC)
    {f fa ft : Bool → ℝ → ℝ → ℝ}
    (hfc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => f i q.1 q.2) M.DomC)
    (hfac : ∀ i, ContinuousOn (fun q : ℝ × ℝ => fa i q.1 q.2) M.DomC)
    (hftc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => ft i q.1 q.2) M.DomC)
    (hfd : ∀ i, ∀ q ∈ M.Dom, HasFDerivAt (fun q : ℝ × ℝ => f i q.1 q.2)
      (fa i q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ft i q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q) :
    M.DynkinAt t a j c f fa ft := by
  intro δ hδ hδa σ1 hσ1
  obtain ⟨σ2, hσ12, hσ2H, hσ2pos⟩ : ∃ σ2 : ℝ, σ1 ≤ σ2 ∧ σ2 < M.T - t ∧ 0 < σ2 :=
    ⟨(σ1 + (M.T - t)) / 2, by linarith [hσ1.2], by linarith [hσ1.2],
      by linarith [hσ1.1, hσ1.2]⟩
  have hKc : IsCompact (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) := isCompact_Icc.prod isCompact_Icc
  have hKm : MeasurableSet (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) :=
    (isClosed_Icc.prod isClosed_Icc).measurableSet
  have hKsub : Icc δ (M.Abar a) ×ˢ Icc t (t + σ2) ⊆ M.DomC := fun q hq => by
    refine ⟨?_, le_trans ht.1 hq.2.1, by linarith [hq.2.2]⟩
    change M.abar < q.1; rw [habar]; exact lt_of_lt_of_le hδ hq.1.1
  have hKA : ∀ q ∈ Icc δ (M.Abar a) ×ˢ Icc t (t + σ2), |q.1| ≤ M.Abar a := fun q hq => by
    rw [abs_of_nonneg (hδ.le.trans hq.1.1)]; exact hq.1.2
  have hcdDom : ∀ i, ContinuousOn (fun q : ℝ × ℝ => M.cderiv i q.1 q.2) M.Dom :=
    fun i => (hcd i).mono M.Dom_subset_DomC
  obtain ⟨Bf, hBf0, hBf⟩ := exists_bound_bool hKc (fun i => (hfc i).mono hKsub)
  obtain ⟨Ba, hBa0, hBa⟩ := exists_bound_bool hKc (fun i => (hfac i).mono hKsub)
  obtain ⟨Bt, hBt0, hBt⟩ := exists_bound_bool hKc (fun i => (hftc i).mono hKsub)
  obtain ⟨Bc, hBc0, hBc⟩ := exists_bound_bool hKc (fun i => (hcc i).mono hKsub)
  obtain ⟨Bd, hBd0, hBd⟩ := exists_bound_bool hKc (fun i => (hcd i).mono hKsub)
  have hLip := lipschitz_box15 habar ht hδ hσ2pos (by linarith) hBa0 hBt0
    (fun i => (hfc i).mono hKsub) hfd hBa hBt
  set Dm := exp ((|M.ρ| + M.rhat + Bd) * σ1) with hDm
  have hDm0 : 0 ≤ Dm := (exp_pos _).le
  -- the identities along good paths
  have hid : ∀ᵐ ω ∂(M.P j),
      IntervalIntegrable (fun σ => M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω)
        volume 0 (M.hit t a j c δ σ1 ω) ∧
      (∫ σ in (0:ℝ)..(M.hit t a j c δ σ1 ω),
        M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) =
          M.IGc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f fa ft ω ∧
      M.Dsc t a j c (M.hit t a j c δ σ1 ω) ω * M.along t a j c f (M.hit t a j c δ σ1 ω) ω =
        f j a t + M.IGc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f fa ft ω -
          M.ILc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f ω +
            M.JSc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f ω := by
    filter_upwards [ae_goodPath15 hf hfeed] with ω hg
    obtain ⟨hcont, hKp, hξ, hDle⟩ := path_facts15 ht hc hδa hσ1 hσ12 hcdDom hBd0 hBd hg
    exact identities15 habar ht hc hδ hσ1 hKm hcdDom (fun i => (hfc i).mono hKsub)
      (fun i => (hfac i).mono hKsub) (fun i => (hftc i).mono hKsub)
      (fun i => (hcc i).mono hKsub) (fun i => (hcd i).mono hKsub) hKA (Abar_nonneg a) hBf0
      hBa0 hBt0 hBc0 hBd0 hDm0 hBf hBa hBt hBc hBd hfd hLip hg hcont hKp hξ hDle
  -- integrability of the truncated terms
  have hgenB := abs_genK_le (M := M) hKA hBf0 hBa0 hBt0 hBc0 hBd0 (Abar_nonneg a) hBf hBa hBt
    hBc hBd
  have hIG : Integrable (M.IGc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f fa ft)
      (M.P j) :=
    Integrable.of_bound (measurable_IGc hc.meas hcdDom hKm (fun i => (hfc i).mono hKsub)
      (fun i => (hfac i).mono hKsub) (fun i => (hftc i).mono hKsub)
      (fun i => (hcc i).mono hKsub) (fun i => (hcd i).mono hKsub)).aestronglyMeasurable _
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_IGc_le hσ1.1 hDm0 hgenB ω)
  have hIL : Integrable (M.ILc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f) (M.P j) :=
    Integrable.of_bound (measurable_ILc hc.meas hcdDom hKm
      (fun i => (hfc i).mono hKsub)).aestronglyMeasurable _
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_ILc_le hσ1.1 hDm0 hBf0 hBf ω)
  obtain ⟨hJS, hJSe⟩ := compensator15 (δ := δ) (Dm := Dm) hc hσ1.1 hcdDom hKm
    (fun i => (hfc i).mono hKsub) hDm0 hBf0 hBf
  have hSV : Integrable (fun ω => f j a t +
      M.IGc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f fa ft ω -
        M.ILc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f ω +
          M.JSc t a j c δ σ1 Dm (Icc δ (M.Abar a) ×ˢ Icc t (t + σ2)) f ω) (M.P j) :=
    (((integrable_const _).add hIG).sub hIL).add hJS
  refine ⟨hid.mono fun ω h => h.1, hIG.congr (hid.mono fun ω h => h.2.1.symm),
    hSV.congr (hid.mono fun ω h => h.2.2.symm), ?_⟩
  set K := Icc δ (M.Abar a) ×ˢ Icc t (t + σ2) with hKdef
  have e1 : ∫ ω, M.Dsc t a j c (M.hit t a j c δ σ1 ω) ω *
      M.along t a j c f (M.hit t a j c δ σ1 ω) ω ∂(M.P j) =
      ∫ ω, (f j a t + M.IGc t a j c δ σ1 Dm K f fa ft ω - M.ILc t a j c δ σ1 Dm K f ω +
        M.JSc t a j c δ σ1 Dm K f ω) ∂(M.P j) :=
    integral_congr_ae (hid.mono fun ω h => h.2.2)
  have e2 : ∫ ω, (∫ σ in (0:ℝ)..(M.hit t a j c δ σ1 ω),
      M.Dsc t a j c σ ω * M.along t a j c (M.gen f fa ft) σ ω) ∂(M.P j) =
      ∫ ω, M.IGc t a j c δ σ1 Dm K f fa ft ω ∂(M.P j) :=
    integral_congr_ae (hid.mono fun ω h => h.2.1)
  have e3 : ∫ ω, (f j a t + M.IGc t a j c δ σ1 Dm K f fa ft ω - M.ILc t a j c δ σ1 Dm K f ω +
      M.JSc t a j c δ σ1 Dm K f ω) ∂(M.P j) =
      f j a t + (∫ ω, M.IGc t a j c δ σ1 Dm K f fa ft ω ∂(M.P j)) -
        (∫ ω, M.ILc t a j c δ σ1 Dm K f ω ∂(M.P j)) +
          ∫ ω, M.JSc t a j c δ σ1 Dm K f ω ∂(M.P j) := by
    have i1 : Integrable (fun ω => f j a t + M.IGc t a j c δ σ1 Dm K f fa ft ω) (M.P j) :=
      (integrable_const _).add hIG
    have i2 : Integrable (fun ω => f j a t + M.IGc t a j c δ σ1 Dm K f fa ft ω -
        M.ILc t a j c δ σ1 Dm K f ω) (M.P j) := i1.sub hIL
    rw [integral_add i2 hJS, integral_sub i1 hIL, integral_add (integrable_const _) hIG,
      integral_const]
    simp
  rw [e1, e2, e3, hJSe]
  ring

end Model

end MFG.Household
