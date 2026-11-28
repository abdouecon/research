import MFGExistence.Lemma13Clamp

/-!
# Lemma 13, Steps 2 and 3: the Euler inequality along paths without a switch, both ways

Let `c` be an optimal plan whose consumption lies in `[c̲, K]` at every date of `[0, T]` (the
clamped plan of `MFGExistence/Lemma13Clamp.lean`), `d ∈ (0, T]` a lag, and
`Λ'(t) = e^{-ρ t + R(t)} c(t)^{-γ}`.

* **Step 2** (`l13_euler_ge`). Saving `ε c` at dates `t ∈ A` and consuming the saving with
  interest at `t + d`, when income has not switched on `(t, t + d]`, is feasible. Its first order
  condition, the Markov property at `t` (no switch with probability `e^{-λ_j d}`) and the choice
  of `A` where the inequality fails give, for almost every date `t` and household,
  `e^{-λ_{j(t)} d} Λ'(t + d) ≤ Λ'(t)` along the path without a switch after `t`. This is the Euler
  inequality (13) restricted to paths without a further switch.
* **Step 3** (`l13_euler_le`). Where wealth is at least `2η`, borrowing `ε c` at `t` and repaying
  at `t + d` is feasible for `d e^{r̂ d} K ≤ η`. Bounding marginal utility by `c̲^{-γ}` on the paths
  with a switch gives the reverse inequality
  `Λ'(t) ≤ e^{-λ_j d} Λ'(t + d) + (1 - e^{-λ_j d}) e^{-ρ (t+d) + R(t+d)} c̲^{-γ}`.

As in Lemma 20, the deviations act on whole sets of dates and households, so no Lebesgue points
are needed; the bounds `c̲ ≤ c ≤ K` make the first order conditions limits of real numbers.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

/-- An optimal plan of the problem on `[0, ∞)` whose consumption lies in `[c̲, K]` at every date
of `[0, T]`. -/
structure L13OptB (M : Model) (ν : Measure IState) (c : ℝ → IState × Path → ℝ) (K : ℝ) : Prop where
  plan : IsPPlan c
  feas : M.PFeasI ν c
  fin : M.JI ν c ≠ ⊥
  opt : M.JI ν c = M.VI ν
  lo : ∀ s ∈ Icc 0 M.T, ∀ p, M.l13_clow ≤ c s p
  hi : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K

variable {M : Model}
variable {ν : Measure IState} {c : ℝ → IState × Path → ℝ} {K : ℝ}

/-- The clamped optimal plan satisfies the bounds. -/
theorem l13_clampC_optB (htail : M.Tail) [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    (hc : IsPPlan c) (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    M.L13OptB ν (M.l13_clampC A0 c) (M.l13_cmax A0) := by
  obtain ⟨h1, h2, h3, h4⟩ := l13_clampC_opt htail hsupp hc hf hJb hopt
  exact ⟨h1, h2, h3, h4, fun s hs p => l13_clampC_ge hs p, fun s hs p => l13_clampC_le hs p⟩

lemma L13OptB.pos (hO : M.L13OptB ν c K) {s : ℝ} (hs : s ∈ Icc 0 M.T) (p : IState × Path) :
    0 < c s p := lt_of_lt_of_le l13_clow_pos (hO.lo s hs p)

lemma L13OptB.K_pos (hO : M.L13OptB ν c K) : 0 < K :=
  lt_of_lt_of_le (hO.pos ⟨le_rfl, M.hT.le⟩ (Classical.arbitrary _))
    (hO.hi 0 ⟨le_rfl, M.hT.le⟩ (Classical.arbitrary _))

/-! ## Utility -/

/-- Concavity: `u(y) - u(x) ≥ y^{-γ} (y - x)`. -/
lemma l13_util_sub_ge_tangent {γ x y : ℝ} (hγ : 0 < γ) (hy : 0 < y) (hx : 0 ≤ x)
    (hx' : 1 ≤ γ → 0 < x) : y ^ (-γ) * (y - x) ≤ util γ y - util γ x := by
  have := util_le_tangent hγ hy hx hx'
  linarith

/-- Utility is bounded on a compact interval of positive consumption. -/
lemma l13_abs_util_le_of_mem {γ lo hi y : ℝ} (hγ : 0 < γ) (hlo : 0 < lo) (h1 : lo ≤ y) (h2 : y ≤ hi) :
    |util γ y| ≤ |util γ lo| + |util γ hi| := by
  have a1 := util_mono hγ hlo h1
  have a2 := util_mono hγ (lt_of_lt_of_le hlo h1) h2
  rw [abs_le]; constructor
  · linarith [neg_abs_le (util γ lo), abs_nonneg (util γ hi)]
  · linarith [le_abs_self (util γ hi), abs_nonneg (util γ lo)]

/-! ## Deviations that move consumption across dates -/

variable (M) in
/-- Consumption `c + a 1_A c + b m`, where `m` is the consumption moved from `A` to `d` later. -/
noncomputable def l13_mvDev (A : Set (ℝ × (IState × Path))) (c : ℝ → IState × Path → ℝ)
    (w : ℝ → ℝ → Path → ℝ) (d a b s : ℝ) (p : IState × Path) : ℝ :=
  c s p + a * A.indicator (fun q => c q.1 q.2) (s, p) + b * M.l13_mvD A c w d s p

section MvDev

variable {A : Set (ℝ × (IState × Path))} {w : ℝ → ℝ → Path → ℝ} {d a b : ℝ}

lemma l13_mvDev_eq_of_not_mem (hA : M.L13MvSet d A) {s : ℝ} (hs : s ∉ Icc 0 M.T) (hd : 0 ≤ d)
    (p : IState × Path) : M.l13_mvDev A c w d a b s p = c s p := by
  unfold l13_mvDev
  rw [l13_indA_eq_zero hA (q := (s, p)) (fun h => hs ⟨h.1.le, by linarith [h.2]⟩),
    l13_mvD_eq_zero hA (fun h => hs ⟨by linarith [h.1], h.2⟩)]
  ring

/-- The deviation is a plan if it is nonnegative. -/
lemma l13_isPPlan_mvDev (hA : M.L13MvSet d A) (hc : IsPPlan c) (hw : L13Weight w) (hd : 0 ≤ d)
    (hnn : ∀ s p, 0 ≤ M.l13_mvDev A c w d a b s p) : IsPPlan (M.l13_mvDev A c w d a b) where
  meas := by
    have e : Function.uncurry (M.l13_mvDev A c w d a b) = fun q =>
        c q.1 q.2 + a * A.indicator (fun q => c q.1 q.2) q +
          b * Function.uncurry (M.l13_mvD A c w d) q := by
      funext q; rfl
    rw [e]
    exact (hc.meas.add ((l13_measurable_indA hA hc).const_mul a)).add
      ((l13_measurable_mvD hA hc hw).const_mul b)
  nonneg := hnn
  adapted := fun σ hσ x ω ω' hn hn' hs => by
    unfold l13_mvDev
    have hiff := hA.adapted σ hσ x ω ω' hn hn' hs
    have hind : A.indicator (fun q => c q.1 q.2) (σ, (x, ω)) =
        A.indicator (fun q => c q.1 q.2) (σ, (x, ω')) := by
      by_cases hq : (σ, (x, ω)) ∈ A
      · rw [indicator_of_mem hq, indicator_of_mem (hiff.mp hq)]
        exact hc.adapted σ hσ x ω ω' hn hn' hs
      · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (hiff.mpr h))]
    rw [hc.adapted σ hσ x ω ω' hn hn' hs, hind, l13_mvD_adapted hA hc hw hd x hn hn' hs]

/-- Wealth of a perturbed plan. -/
lemma l13_pw_perturb {c' : ℝ → IState × Path → ℝ} {f : ℝ → ℝ} {p : IState × Path} {σ : ℝ}
    (hcI : IntervalIntegrable (fun s => c s p) volume 0 σ)
    (hfI : IntervalIntegrable f volume 0 σ) (he : ∀ s, c' s p = c s p + f s) :
    M.pw c' σ p = M.pw c σ p - exp (M.R σ) * ∫ s in (0:ℝ)..σ, exp (-M.R s) * f s := by
  rw [M.pw_eq, M.pw_eq]
  have h1 : IntervalIntegrable (fun s => exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p))
      volume 0 σ := by
    have := (M.intervalIntegrable_ey p.1.2 p.2 0 σ).sub
      (hcI.continuousOn_mul M.continuous_R.neg.rexp.continuousOn)
    exact this.congr (fun s _ => by simp only [Pi.neg_apply]; ring)
  have h2 : IntervalIntegrable (fun s => exp (-M.R s) * f s) volume 0 σ :=
    hfI.continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have e : ∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c' s p) =
      (∫ s in (0:ℝ)..σ, exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p)) -
        ∫ s in (0:ℝ)..σ, exp (-M.R s) * f s := by
    rw [← intervalIntegral.integral_sub h1 h2]
    congr 1; funext s; rw [he]; ring
  rw [e]; ring

lemma l13_intervalIntegrable_indA (hA : M.L13MvSet d A) (hc : IsPPlan c) (hd : 0 ≤ d) (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) (p : IState × Path) (u v : ℝ) :
    IntervalIntegrable (fun s => A.indicator (fun q => c q.1 q.2) (s, p)) volume u v := by
  have hm : Measurable fun s => A.indicator (fun q => c q.1 q.2) (s, p) := by
    have := (l13_measurable_indA hA hc).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, id] using this
  refine l13_intervalIntegrable_of_bdd hm (C := K) (fun s => ?_) u v
  rw [abs_of_nonneg (l13_indA_nonneg hc _)]
  exact l13_indA_le hA hd hK0 hK _

lemma l13_intervalIntegrable_mvD (hA : M.L13MvSet d A) (hc : IsPPlan c) (hw : L13Weight w) (hd : 0 ≤ d)
    (hK0 : 0 ≤ K) (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) (p : IState × Path) (u v : ℝ) :
    IntervalIntegrable (fun s => M.l13_mvD A c w d s p) volume u v := by
  have hm : Measurable fun s => M.l13_mvD A c w d s p := by
    have := (l13_measurable_mvD hA hc hw).comp (measurable_id.prodMk (measurable_const (a := p)))
    simpa only [Function.comp_def, Function.uncurry_apply_pair, id] using this
  refine l13_intervalIntegrable_of_bdd hm (C := K * exp (M.rhat * d)) (fun s => ?_) u v
  rw [abs_of_nonneg (l13_mvD_nonneg hc hw s p)]
  exact l13_mvD_le hA hw hd hK0 hK s p hc

/-- Wealth of the deviation. -/
lemma l13_pw_mvDev (hA : M.L13MvSet d A) (hc : IsPPlan c) (hw : L13Weight w) (hd : 0 ≤ d) (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) {p : IState × Path} {σ : ℝ}
    (hcI : IntervalIntegrable (fun s => c s p) volume 0 σ) :
    M.pw (M.l13_mvDev A c w d a b) σ p = M.pw c σ p - exp (M.R σ) *
      (a * (∫ s in (0:ℝ)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p)) +
        b * ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.l13_mvD A c w d s p) := by
  have hI1 := l13_intervalIntegrable_indA hA hc hd hK0 hK p 0 σ
  have hI2 := l13_intervalIntegrable_mvD hA hc hw hd hK0 hK p 0 σ
  rw [l13_pw_perturb (f := fun s => a * A.indicator (fun q => c q.1 q.2) (s, p) +
    b * M.l13_mvD A c w d s p) hcI ((hI1.const_mul a).add (hI2.const_mul b))
    (fun s => by unfold l13_mvDev; ring)]
  congr 2
  have h1 : IntervalIntegrable (fun s => exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p))
      volume 0 σ := hI1.continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have h2 : IntervalIntegrable (fun s => exp (-M.R s) * M.l13_mvD A c w d s p) volume 0 σ :=
    hI2.continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have e1 : ∫ s in (0:ℝ)..σ, exp (-M.R s) *
      (a * A.indicator (fun q => c q.1 q.2) (s, p) + b * M.l13_mvD A c w d s p) =
      ∫ s in (0:ℝ)..σ, (a * (exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p)) +
        b * (exp (-M.R s) * M.l13_mvD A c w d s p)) := by
    congr 1; funext s; ring
  rw [e1, intervalIntegral.integral_add (h1.const_mul a) (h2.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The payoff of a deviation that stays in `[lo, hi]` on `[0, T]`, `lo > 0`, is integrable. -/
lemma l13_integrable_prun_mvDev [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) (hA : M.L13MvSet d A)
    (hw : L13Weight w) (hd : 0 ≤ d) {lo hi : ℝ} (hlo : 0 < lo)
    (hb : ∀ s ∈ Icc 0 M.T, ∀ p, lo ≤ M.l13_mvDev A c w d a b s p ∧ M.l13_mvDev A c w d a b s p ≤ hi) :
    Integrable (M.prun (M.l13_mvDev A c w d a b)) (M.pmeasI ν) ∧
      M.PPos (M.pmeasI ν) (M.l13_mvDev A c w d a b) := by
  obtain ⟨hpc, hic⟩ := M.JI_ne_bot hO.fin
  have hP : Measurable (Function.uncurry (M.l13_mvDev A c w d a b)) := by
    have e : Function.uncurry (M.l13_mvDev A c w d a b) = fun q =>
        c q.1 q.2 + a * A.indicator (fun q => c q.1 q.2) q +
          b * Function.uncurry (M.l13_mvD A c w d) q := by
      funext q; rfl
    rw [e]
    exact (hO.plan.meas.add ((l13_measurable_indA hA hO.plan).const_mul a)).add
      ((l13_measurable_mvD hA hO.plan hw).const_mul b)
  have hdiff : Integrable (fun q => M.prun (M.l13_mvDev A c w d a b) q - M.prun c q) (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates ((M.measurable_prun hP).sub (M.measurable_prun hO.plan.meas))
      (C := (|util M.γ lo| + |util M.γ hi|) + (|util M.γ M.l13_clow| + |util M.γ K|))
      (fun q => ?_) (fun q hq => ?_)
    · by_cases hq : q.1 ∈ Icc 0 M.T
      · unfold prun
        have h1 := l13_abs_util_le_of_mem M.hγ hlo (hb q.1 hq q.2).1 (hb q.1 hq q.2).2
        have h2 := l13_abs_util_le_of_mem M.hγ l13_clow_pos (hO.lo q.1 hq q.2) (hO.hi q.1 hq q.2)
        have he : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, hq.1])
        have he0 := exp_pos (-(M.ρ * q.1))
        rw [← mul_sub, abs_mul, abs_of_pos he0]
        have h3 : |util M.γ (M.l13_mvDev A c w d a b q.1 q.2) - util M.γ (c q.1 q.2)| ≤
            (|util M.γ lo| + |util M.γ hi|) + (|util M.γ M.l13_clow| + |util M.γ K|) :=
          le_trans (abs_sub _ _) (add_le_add h1 h2)
        calc exp (-(M.ρ * q.1)) * |util M.γ (M.l13_mvDev A c w d a b q.1 q.2) - util M.γ (c q.1 q.2)|
            ≤ 1 * ((|util M.γ lo| + |util M.γ hi|) + (|util M.γ M.l13_clow| + |util M.γ K|)) :=
              mul_le_mul he h3 (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · unfold prun
        rw [l13_mvDev_eq_of_not_mem hA hq hd, sub_self, abs_zero]
        positivity
    · unfold prun; rw [l13_mvDev_eq_of_not_mem hA hq hd, sub_self]
  refine ⟨?_, ?_⟩
  · have := hic.add hdiff
    refine this.congr (ae_of_all _ fun q => ?_)
    simp only [Pi.add_apply]; ring
  · intro hγ
    filter_upwards [hpc hγ] with q hq
    by_cases hq' : q.1 ∈ Icc 0 M.T
    · exact lt_of_lt_of_le hlo (hb q.1 hq' q.2).1
    · rw [l13_mvDev_eq_of_not_mem hA hq' hd]; exact hq

end MvDev

/-! ## Real inequalities for the two deviations -/

/-- Saving: consuming `x - ε i + ε m` instead of `x`. -/
lemma l13_util_save_ge {γ x ia m ε lo S : ℝ} (hγ : 0 < γ) (hlo : 0 < lo) (hx : lo ≤ x)
    (hia0 : 0 ≤ ia) (hia : ia ≤ x) (hm0 : 0 ≤ m) (hm : m ≤ S) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε * ((1 + ε * S / lo) ^ (-γ) * (x ^ (-γ) * m) - (1 - ε) ^ (-γ) * (x ^ (-γ) * ia)) ≤
      util γ (x - ε * ia + ε * m) - util γ x := by
  have hx0 : 0 < x := lt_of_lt_of_le hlo hx
  obtain ⟨y, hy⟩ : ∃ y, y = x - ε * ia + ε * m := ⟨_, rfl⟩
  rw [← hy]
  have hy1 : (1 - ε) * x ≤ y := by rw [hy]; nlinarith
  have hy0 : 0 < y := lt_of_lt_of_le (mul_pos (by linarith) hx0) hy1
  have hS0 : 0 ≤ S := le_trans hm0 hm
  have hy2 : y ≤ x * (1 + ε * S / lo) := by
    have h1 : ε * m ≤ ε * S := mul_le_mul_of_nonneg_left hm hε0.le
    have h2 : ε * S ≤ x * (ε * S / lo) := by
      rw [← mul_div_assoc, le_div_iff₀ hlo]
      nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hε0.le hS0)]
    rw [hy]; nlinarith [mul_nonneg hε0.le hia0]
  have ht := l13_util_sub_ge_tangent hγ hy0 hx0.le (fun _ => hx0)
  have hneg : -γ ≤ 0 := by linarith
  have h1 : (x * (1 + ε * S / lo)) ^ (-γ) ≤ y ^ (-γ) := rpow_le_rpow_of_nonpos hy0 hy2 hneg
  have h2 : y ^ (-γ) ≤ ((1 - ε) * x) ^ (-γ) :=
    rpow_le_rpow_of_nonpos (mul_pos (by linarith) hx0) hy1 hneg
  rw [mul_rpow hx0.le (by positivity)] at h1
  rw [mul_rpow (by linarith) hx0.le] at h2
  have e : y - x = ε * (m - ia) := by rw [hy]; ring
  rw [e] at ht
  have h3 : (1 + ε * S / lo) ^ (-γ) * (x ^ (-γ) * m) ≤ y ^ (-γ) * m := by
    rw [← mul_assoc, mul_comm ((1 + ε * S / lo) ^ (-γ))]
    exact mul_le_mul_of_nonneg_right h1 hm0
  have h4 : y ^ (-γ) * ia ≤ (1 - ε) ^ (-γ) * (x ^ (-γ) * ia) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hia0
  nlinarith [mul_le_mul_of_nonneg_left h3 hε0.le, mul_le_mul_of_nonneg_left h4 hε0.le]

/-- Borrowing: consuming `x + ε i - ε m` instead of `x`. -/
lemma l13_util_borrow_ge {γ x ia m ε lo S : ℝ} (hγ : 0 < γ) (hlo : 0 < lo) (hx : lo ≤ x)
    (hia0 : 0 ≤ ia) (hia : ia ≤ x) (hm0 : 0 ≤ m) (hm : m ≤ S) (hε0 : 0 < ε)
    (hεS : ε * S < lo) :
    ε * ((1 + ε) ^ (-γ) * (x ^ (-γ) * ia) - (1 - ε * S / lo) ^ (-γ) * (x ^ (-γ) * m)) ≤
      util γ (x + ε * ia - ε * m) - util γ x := by
  have hx0 : 0 < x := lt_of_lt_of_le hlo hx
  have hS0 : 0 ≤ S := le_trans hm0 hm
  obtain ⟨y, hy⟩ : ∃ y, y = x + ε * ia - ε * m := ⟨_, rfl⟩
  rw [← hy]
  have hθ : 0 < 1 - ε * S / lo := by
    rw [sub_pos, div_lt_one hlo]; exact hεS
  have hy1 : x * (1 - ε * S / lo) ≤ y := by
    have h1 : ε * m ≤ ε * S := mul_le_mul_of_nonneg_left hm hε0.le
    have h2 : x * (ε * S / lo) ≥ ε * S := by
      rw [← mul_div_assoc, ge_iff_le, le_div_iff₀ hlo]
      nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hε0.le hS0)]
    rw [hy]; nlinarith [mul_nonneg hε0.le hia0]
  have hy0 : 0 < y := lt_of_lt_of_le (mul_pos hx0 hθ) hy1
  have hy2 : y ≤ (1 + ε) * x := by rw [hy]; nlinarith [mul_nonneg hε0.le hm0]
  have ht := l13_util_sub_ge_tangent hγ hy0 hx0.le (fun _ => hx0)
  have hneg : -γ ≤ 0 := by linarith
  have h1 : ((1 + ε) * x) ^ (-γ) ≤ y ^ (-γ) := rpow_le_rpow_of_nonpos hy0 hy2 hneg
  have h2 : y ^ (-γ) ≤ (x * (1 - ε * S / lo)) ^ (-γ) :=
    rpow_le_rpow_of_nonpos (mul_pos hx0 hθ) hy1 hneg
  rw [mul_rpow (by linarith) hx0.le] at h1
  rw [mul_rpow hx0.le hθ.le] at h2
  have e : y - x = ε * (ia - m) := by rw [hy]; ring
  rw [e] at ht
  have h3 : (1 + ε) ^ (-γ) * (x ^ (-γ) * ia) ≤ y ^ (-γ) * ia := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hia0
  have h4 : y ^ (-γ) * m ≤ (1 - ε * S / lo) ^ (-γ) * (x ^ (-γ) * m) := by
    rw [← mul_assoc, mul_comm ((1 - ε * S / lo) ^ (-γ))]
    exact mul_le_mul_of_nonneg_right h2 hm0
  nlinarith [mul_le_mul_of_nonneg_left h3 hε0.le, mul_le_mul_of_nonneg_left h4 hε0.le]

lemma l13_indA_le_self {A : Set (ℝ × (IState × Path))} (hc : IsPPlan c) (q : ℝ × (IState × Path)) :
    A.indicator (fun q => c q.1 q.2) q ≤ c q.1 q.2 := by
  by_cases hq : q ∈ A
  · rw [indicator_of_mem hq]
  · rw [indicator_of_notMem hq]; exact hc.nonneg _ _

/-- `θ(ε) → 1` as `ε → 0` for the factors of the first order conditions. -/
lemma l13_tendsto_rpow_one_add {k γ : ℝ} :
    Tendsto (fun n : ℕ => (1 + k * (1 / 2 * (1 / ((n:ℝ) + 1)))) ^ (-γ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => 1 + k * (1 / 2 * (1 / ((n:ℝ) + 1)))) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).add ((h0.const_mul (1 / 2)).const_mul k)
    simpa using this
  have := h1.rpow_const (p := -γ) (Or.inl one_ne_zero)
  simpa using this

/-! ## Step 2: the saving deviation -/

set_option maxHeartbeats 4000000 in
-- the first order condition of the saving deviation elaborates slowly
/-- **The first order condition of the saving deviation.** -/
theorem l13_foc_save (htail : M.Tail) [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) {d : ℝ}
    (hd : 0 < d) {A : Set (ℝ × (IState × Path))} (hA : M.L13MvSet d A) :
    ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2) ∂(M.pmeasI ν) ≤
      ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
        ∂(M.pmeasI ν) := by
  have hK0 := hO.K_pos.le
  obtain ⟨S, hS⟩ : ∃ S, S = K * exp (M.rhat * d) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hmvle : ∀ s p, M.l13_mvD A c l13_nsw d s p ≤ S := fun s p => by
    rw [hS]; exact l13_mvD_le hA l13_weight_nsw hd.le hK0 hO.hi s p hO.plan
  have hcγ : ∀ q : ℝ × (IState × Path), q.1 ∈ Icc 0 M.T → c q.1 q.2 ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
    fun q hq => rpow_le_rpow_of_nonpos l13_clow_pos (hO.lo q.1 hq q.2) (by linarith [M.hγ])
  have hexp1 : ∀ q : ℝ × (IState × Path), q.1 ∈ Icc 0 M.T → exp (-(M.ρ * q.1)) ≤ 1 :=
    fun q hq => exp_le_one_iff.mpr (by nlinarith [M.hρ, hq.1])
  have hcm : Measurable fun q : ℝ × (IState × Path) => c q.1 q.2 ^ (-M.γ) :=
    hO.plan.meas.pow_const _
  have hem : Measurable fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) :=
    (measurable_fst.const_mul M.ρ).neg.exp
  -- the two sides are integrable
  have hI1 : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2)) (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates (hem.mul (hcm.mul (l13_measurable_mvD hA hO.plan l13_weight_nsw)))
      (C := M.l13_clow ^ (-M.γ) * S) (fun q => ?_) (fun q hq => ?_)
    · by_cases hq : q.1 ∈ Icc 0 M.T
      · rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _)
          (l13_mvD_nonneg hO.plan l13_weight_nsw _ _)))]
        calc exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2)
            ≤ 1 * (M.l13_clow ^ (-M.γ) * S) :=
              mul_le_mul (hexp1 q hq) (mul_le_mul (hcγ q hq) (hmvle _ _)
                (l13_mvD_nonneg hO.plan l13_weight_nsw _ _) (rpow_nonneg l13_clow_pos.le _))
                (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _)
                  (l13_mvD_nonneg hO.plan l13_weight_nsw _ _)) zero_le_one
          _ = _ := one_mul _
      · rw [l13_mvD_eq_zero hA (fun h => hq ⟨by linarith [h.1], h.2⟩), mul_zero, mul_zero,
          abs_zero]
        exact mul_nonneg (rpow_nonneg l13_clow_pos.le _) hS0
    · rw [l13_mvD_eq_zero hA (fun h => hq ⟨by linarith [h.1], h.2⟩), mul_zero, mul_zero]
  have hI2 : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))
      (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates (hem.mul (hcm.mul (l13_measurable_indA hA hO.plan)))
      (C := M.l13_clow ^ (-M.γ) * K) (fun q => ?_) (fun q hq => ?_)
    · by_cases hq : q.1 ∈ Icc 0 M.T
      · rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _)
          (l13_indA_nonneg hO.plan _)))]
        calc exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
            ≤ 1 * (M.l13_clow ^ (-M.γ) * K) :=
              mul_le_mul (hexp1 q hq) (mul_le_mul (hcγ q hq) (l13_indA_le hA hd.le hK0 hO.hi q)
                (l13_indA_nonneg hO.plan _) (rpow_nonneg l13_clow_pos.le _))
                (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _) (l13_indA_nonneg hO.plan _))
                zero_le_one
          _ = _ := one_mul _
      · rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero,
          abs_zero]
        exact mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0
    · rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero]
  obtain ⟨I1, hI1d⟩ : ∃ I, I = ∫ q, exp (-(M.ρ * q.1)) *
      (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2) ∂(M.pmeasI ν) := ⟨_, rfl⟩
  obtain ⟨I2, hI2d⟩ : ∃ I, I = ∫ q, exp (-(M.ρ * q.1)) *
      (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q) ∂(M.pmeasI ν) := ⟨_, rfl⟩
  rw [← hI1d, ← hI2d]
  -- the inequality for each `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      (1 + ε * S / M.l13_clow) ^ (-M.γ) * I1 ≤ (1 - ε) ^ (-M.γ) * I2 := by
    intro ε hε0 hε1
    have hnn : ∀ s p, 0 ≤ M.l13_mvDev A c l13_nsw d (-ε) ε s p := by
      intro s p
      unfold l13_mvDev
      have h1 := l13_indA_le_self (A := A) hO.plan (s, p)
      have h2 := l13_mvD_nonneg (M := M) (A := A) (d := d) hO.plan l13_weight_nsw s p
      have h3 := l13_indA_nonneg (A := A) hO.plan (s, p)
      nlinarith
    have hP := l13_isPPlan_mvDev hA hO.plan l13_weight_nsw hd.le hnn
    have hb : ∀ s ∈ Icc 0 M.T, ∀ p, (1 - ε) * M.l13_clow ≤ M.l13_mvDev A c l13_nsw d (-ε) ε s p ∧
        M.l13_mvDev A c l13_nsw d (-ε) ε s p ≤ K + ε * S := by
      intro s hs p
      unfold l13_mvDev
      have h1 := l13_indA_le_self (A := A) hO.plan (s, p)
      have h2 := l13_mvD_nonneg (M := M) (A := A) (d := d) hO.plan l13_weight_nsw s p
      have h3 := l13_indA_nonneg (A := A) hO.plan (s, p)
      have h4 := hO.lo s hs p
      have h5 := hO.hi s hs p
      have h6 := hmvle s p
      constructor <;> nlinarith
    obtain ⟨hiP, hpP⟩ := l13_integrable_prun_mvDev hO hA l13_weight_nsw hd.le
      (mul_pos (by linarith) l13_clow_pos) hb
    have hF : M.PFeasI ν (M.l13_mvDev A c l13_nsw d (-ε) ε) := by
      filter_upwards [hO.feas] with p hp
      intro σ hσ
      refine ⟨?_, ?_⟩
      · have := ((hp σ hσ).1.add ((l13_intervalIntegrable_indA hA hO.plan hd.le hK0 hO.hi p 0 σ).const_mul
          (-ε))).add ((l13_intervalIntegrable_mvD hA hO.plan l13_weight_nsw hd.le hK0 hO.hi p 0 σ).const_mul ε)
        exact this
      · rw [l13_pw_mvDev hA hO.plan l13_weight_nsw hd.le hK0 hO.hi (hp σ hσ).1]
        have hle := l13_integral_mvD_le hA hO.plan l13_weight_nsw hd.le hK0 hO.hi hσ p
        have h0 := (hp σ hσ).2
        have he := exp_pos (M.R σ)
        nlinarith [mul_nonneg (mul_nonneg he.le hε0.le) (sub_nonneg.mpr hle)]
    have hopt := M.integral_prun_le_of_opt hO.fin hO.opt hP hF hpP hiP
    obtain ⟨hpc, hic⟩ := M.JI_ne_bot hO.fin
    -- the pointwise inequality
    have hpt : ∀ q : ℝ × (IState × Path),
        ε * ((1 + ε * S / M.l13_clow) ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
          (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2)) - (1 - ε) ^ (-M.γ) *
          (exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))) ≤
        M.prun (M.l13_mvDev A c l13_nsw d (-ε) ε) q - M.prun c q := by
      intro q
      by_cases hq : q.1 ∈ Icc 0 M.T
      · have h := l13_util_save_ge M.hγ l13_clow_pos (hO.lo q.1 hq q.2)
          (l13_indA_nonneg (A := A) hO.plan q) (l13_indA_le_self (A := A) hO.plan q)
          (l13_mvD_nonneg (M := M) (A := A) (d := d) hO.plan l13_weight_nsw q.1 q.2) (hmvle q.1 q.2) hε0
          (by linarith)
        have he := exp_pos (-(M.ρ * q.1))
        have e : M.l13_mvDev A c l13_nsw d (-ε) ε q.1 q.2 = c q.1 q.2 -
            ε * A.indicator (fun q => c q.1 q.2) q + ε * M.l13_mvD A c l13_nsw d q.1 q.2 := by
          unfold l13_mvDev; ring
        unfold prun
        rw [e]
        have := mul_le_mul_of_nonneg_left h he.le
        nlinarith
      · rw [l13_mvD_eq_zero hA (fun h => hq ⟨by linarith [h.1], h.2⟩),
          l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩)]
        unfold prun
        rw [l13_mvDev_eq_of_not_mem hA hq hd.le]
        simp
    have hL : Integrable (fun q : ℝ × (IState × Path) =>
        ε * ((1 + ε * S / M.l13_clow) ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
          (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2)) - (1 - ε) ^ (-M.γ) *
          (exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))))
        (M.pmeasI ν) := ((hI1.const_mul _).sub (hI2.const_mul _)).const_mul ε
    have hR : Integrable (fun q => M.prun (M.l13_mvDev A c l13_nsw d (-ε) ε) q - M.prun c q)
        (M.pmeasI ν) := hiP.sub hic
    have hint := integral_mono hL hR hpt
    rw [integral_const_mul, integral_sub (hI1.const_mul _) (hI2.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hiP hic, ← hI1d, ← hI2d] at hint
    have : ε * ((1 + ε * S / M.l13_clow) ^ (-M.γ) * I1 - (1 - ε) ^ (-M.γ) * I2) ≤ 0 := by linarith
    have h3 := (mul_nonpos_iff.mp this)
    rcases h3 with ⟨_, h4⟩ | ⟨h4, _⟩
    · linarith
    · linarith
  -- let `ε → 0`
  have h1 := l13_tendsto_rpow_one_add (k := S / M.l13_clow) (γ := M.γ)
  have h2 := l13_tendsto_rpow_one_add (k := -1) (γ := M.γ)
  have hlim1 : Tendsto (fun n : ℕ => (1 + (1 / 2 * (1 / ((n:ℝ) + 1))) * S / M.l13_clow) ^ (-M.γ) * I1)
      atTop (𝓝 (1 * I1)) := by
    refine (h1.congr fun n => ?_).mul_const I1
    congr 1; ring
  have hlim2 : Tendsto (fun n : ℕ => (1 - 1 / 2 * (1 / ((n:ℝ) + 1))) ^ (-M.γ) * I2)
      atTop (𝓝 (1 * I2)) := by
    refine (h2.congr fun n => ?_).mul_const I2
    congr 1; ring
  rw [one_mul] at hlim1 hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n => ?_)
  have hpos : 0 < 1 / 2 * (1 / ((n:ℝ) + 1)) := by positivity
  have hle : 1 / 2 * (1 / ((n:ℝ) + 1)) ≤ 1 / 2 := by
    have : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  exact key _ hpos hle


/-- A nonnegative integrable function with nonpositive integral vanishes almost everywhere, so a
set on which it is positive is null. -/
lemma l13_null_of_integral_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hle : ∫ x, f x ∂μ ≤ 0) {B : Set α}
    (hpos : ∀ x ∈ B, 0 < f x) : μ B = 0 := by
  have h0 : ∫ x, f x ∂μ = 0 := le_antisymm hle (integral_nonneg hf0)
  have hz := (integral_eq_zero_iff_of_nonneg hf0 hfi).mp h0
  rw [Filter.EventuallyEq, ae_iff] at hz
  refine measure_mono_null (fun x hx => ?_) hz
  exact (hpos x hx).ne'

lemma l13_nsw_eq_zero_of_ne_one {t s : ℝ} {ω : Path} (h : l13_nsw t s ω ≠ 1) : l13_nsw t s ω = 0 := by
  unfold l13_nsw at h ⊢
  split_ifs at h ⊢ with h'
  · exact absurd rfl h
  · rfl

/-- The state at a date is a measurable function of the date and the household. -/
lemma l13_measurable_state_dates :
    Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
  measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
    measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)

/-- Along a path without a switch, consumption `d` later is that along the path without a
switch, so integrals against `c(t + d)^{-γ}` on the event of no switch are integrals against the
consumption along the path without a switch. -/
lemma l13_integral_calm_swap [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) {d : ℝ} (hd : 0 < d)
    (hdT : d ≤ M.T) {A : Set (ℝ × (IState × Path))} (hA : M.L13MvSet d A) :
    ∫ q, (exp (-(M.ρ * (q.1 + d))) * c (q.1 + d) q.2 ^ (-M.γ)) *
        (exp (M.R (q.1 + d) - M.R q.1) * A.indicator (fun q => c q.1 q.2) q *
          l13_nsw q.1 (q.1 + d) q.2.2) ∂(M.pmeasI ν) =
      ∫ q, (exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * M.l13_calmC c d q ^ (-M.γ) *
        A.indicator (fun q => c q.1 q.2) q) * l13_nsw q.1 (q.1 + d) q.2.2 ∂(M.pmeasI ν) := by
  refine integral_congr_ae ?_
  filter_upwards [st_ae_pmeasI_of_ae (M.lk_ae_nice ν)] with q hq
  have he : exp (-(M.ρ * (q.1 + d))) * exp (M.R (q.1 + d) - M.R q.1) =
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) := by rw [← exp_add]
  by_cases hns : l13_nsw q.1 (q.1 + d) q.2.2 = 1
  · by_cases hq1 : 0 ≤ q.1
    · rw [l13_calmC_eq hO.plan hd.le hdT hq1 hq hns, ← he]
      simp only [Prod.mk.eta]
      ring
    · rw [l13_indA_eq_zero hA (fun h => hq1 h.1.le)]
      ring
  · have h0 : l13_nsw q.1 (q.1 + d) q.2.2 = 0 := by
      unfold l13_nsw at hns ⊢; split_ifs at hns ⊢ <;> simp_all
    rw [h0]; ring

/-- **Step 2 of the proof of Lemma 13: the Euler inequality along paths without a switch.**
For almost every date `t ∈ (0, T - d]` and household, with `j` the state at `t` and `c̃` the
consumption at `t + d` along the path without a switch after `t`,
`e^{-ρ (t+d) + R(t, t+d) - λ_j d} c̃^{-γ} ≤ e^{-ρ t} c(t)^{-γ}`. -/
theorem l13_euler_ge (htail : M.Tail) [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) {d : ℝ}
    (hd : 0 < d) (hdT : d ≤ M.T) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Ioc 0 (M.T - d) →
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1) -
          M.lam (state q.2.1.2 q.1 q.2.2) * d) * M.l13_calmC c d q ^ (-M.γ) ≤
        exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) := by
  have hK0 := hO.K_pos.le
  obtain ⟨f1, hf1⟩ : ∃ f1 : ℝ × (IState × Path) → ℝ, f1 = fun q =>
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1) -
        M.lam (state q.2.1.2 q.1 q.2.2) * d) * M.l13_calmC c d q ^ (-M.γ) := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f0 : ℝ × (IState × Path) → ℝ, f0 = fun q =>
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) := ⟨_, rfl⟩
  have hstm := l13_measurable_state_dates
  have hcm1 : Measurable fun q : ℝ × (IState × Path) => M.l13_calmC c d q ^ (-M.γ) :=
    (l13_measurable_calmC (M := M) hO.plan.meas d).pow_const _
  have hf1m : Measurable f1 := by
    rw [hf1]
    refine Measurable.mul ?_ hcm1
    refine Measurable.exp ?_
    refine Measurable.sub ?_ ((((measurable_from_top (f := M.lam)).comp hstm).mul_const d))
    exact ((measurable_fst.add_const d).const_mul M.ρ).neg.add
      ((M.continuous_R.measurable.comp (measurable_fst.add_const d)).sub
        (M.continuous_R.measurable.comp measurable_fst))
  have hf0m : Measurable f0 := by
    rw [hf0]
    exact (measurable_fst.const_mul M.ρ).neg.exp.mul (hO.plan.meas.pow_const _)
  obtain ⟨A, hAdef⟩ : ∃ A : Set (ℝ × (IState × Path)), A =
      {q | q.1 ∈ Ioc 0 (M.T - d) ∧ f0 q < f1 q} := ⟨_, rfl⟩
  have hA : M.L13MvSet d A := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hAdef]
      exact (measurableSet_Ioc.preimage measurable_fst).inter (measurableSet_lt hf0m hf1m)
    · intro τ hτ x ω ω' hn hn' hs
      have e0 : f0 (τ, (x, ω)) = f0 (τ, (x, ω')) := by
        rw [hf0]; simp only; rw [hO.plan.adapted τ hτ x ω ω' hn hn' hs]
      have e1 : f1 (τ, (x, ω)) = f1 (τ, (x, ω')) := by
        rw [hf1]; simp only
        rw [state_eq_of_sameHist hs ⟨hτ, le_rfl⟩ x.2,
          l13_calmC_adapted hO.plan hd.le hτ x hn hn' hs]
      rw [hAdef]; simp only [mem_ofPred_eq, e0, e1]
    · intro q hq; rw [hAdef] at hq; exact hq.1
  -- the first order condition, at the earlier date
  have hfoc := l13_foc_save htail hO hd hA
  have e1 : ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c l13_nsw d q.1 q.2)
      ∂(M.pmeasI ν) = ∫ q, (exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ)) *
        M.l13_mvD A c l13_nsw d q.1 q.2 ∂(M.pmeasI ν) := by
    congr 1; funext q; ring
  rw [e1, l13_integral_mvD_shift hA hd.le] at hfoc
  simp only at hfoc
  rw [l13_integral_calm_swap hO hd hdT hA] at hfoc
  -- the Markov property at the earlier date
  have hcalm : ∀ q : ℝ × (IState × Path), q ∈ A → M.l13_clow ≤ M.l13_calmC c d q := by
    intro q hq
    have h := hA.dates q hq
    exact hO.lo _ ⟨by linarith [h.1], by linarith [h.2]⟩ _
  obtain ⟨G, hG⟩ : ∃ G : ℝ × (IState × Path) → ℝ, G = fun q =>
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * M.l13_calmC c d q ^ (-M.γ) *
        A.indicator (fun q => c q.1 q.2) q := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hG]
    refine Measurable.mul (Measurable.mul ?_ hcm1) (l13_measurable_indA hA hO.plan)
    exact (((measurable_fst.add_const d).const_mul M.ρ).neg.add
      ((M.continuous_R.measurable.comp (measurable_fst.add_const d)).sub
        (M.continuous_R.measurable.comp measurable_fst))).exp
  have hGb : ∀ q, |G q| ≤ exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K) := by
    intro q
    rw [hG]; simp only
    by_cases hq : q ∈ A
    · have h := hA.dates q hq
      have h1 : exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) ≤ exp (M.rhat * d) := by
        refine exp_le_exp.mpr ?_
        have := M.R_lip (q.1 + d) q.1
        rw [abs_le, show q.1 + d - q.1 = d by ring, abs_of_nonneg hd.le] at this
        nlinarith [M.hρ, h.1, M.rhat_nonneg]
      have h2 : M.l13_calmC c d q ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
        rpow_le_rpow_of_nonpos l13_clow_pos (hcalm q hq) (by linarith [M.hγ])
      have h3 := l13_indA_le (M := M) (c := c) (A := A) hA hd.le hK0 hO.hi q
      have h4 := l13_indA_nonneg (A := A) hO.plan q
      have h5 : 0 ≤ M.l13_calmC c d q ^ (-M.γ) :=
        rpow_nonneg (le_trans l13_clow_pos.le (hcalm q hq)) _
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le h5) h4)]
      calc exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * M.l13_calmC c d q ^ (-M.γ) *
            A.indicator (fun q => c q.1 q.2) q
          ≤ exp (M.rhat * d) * M.l13_clow ^ (-M.γ) * K :=
            mul_le_mul (mul_le_mul h1 h2 h5 (exp_pos _).le) h3 h4
              (mul_nonneg (exp_pos _).le (rpow_nonneg l13_clow_pos.le _))
        _ = _ := by ring
    · rw [indicator_of_notMem hq, mul_zero, abs_zero]
      exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0)
  have hG0 : ∀ q, q.1 ∉ Icc 0 M.T → G q = 0 := by
    intro q hq
    rw [hG]; simp only
    rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero]
  have hGad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      G (τ, (x, ω)) = G (τ, (x, ω')) := by
    intro τ hτ x ω ω' hn hn' hs
    rw [hG]; simp only
    have hiff := hA.adapted τ hτ x ω ω' hn hn' hs
    have hind : A.indicator (fun q => c q.1 q.2) (τ, (x, ω)) =
        A.indicator (fun q => c q.1 q.2) (τ, (x, ω')) := by
      by_cases hq : (τ, (x, ω)) ∈ A
      · rw [indicator_of_mem hq, indicator_of_mem (hiff.mp hq)]
        exact hO.plan.adapted τ hτ x ω ω' hn hn' hs
      · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (hiff.mpr h))]
    rw [l13_calmC_adapted hO.plan hd.le hτ x hn hn' hs, hind]
  have hmk := l13_integral_nsw_dates (M := M) (ν := ν) hd.le hGm hGb hG0 hGad
  have hfoc' : ∫ q, G q * l13_nsw q.1 (q.1 + d) q.2.2 ∂(M.pmeasI ν) ≤
      ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
        ∂(M.pmeasI ν) := by
    rw [hG]; exact hfoc
  rw [hmk] at hfoc'
  -- the integrand is `1_A c (f₁ - f₀) ≥ 0`, positive on `A`
  have hdiff : ∀ q, G q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) -
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q) =
      A.indicator (fun q => c q.1 q.2) q * (f1 q - f0 q) := by
    intro q
    rw [hG, hf1, hf0]; simp only
    have e : exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1) -
        M.lam (state q.2.1.2 q.1 q.2.2) * d) =
        exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) *
          exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) := by
      rw [← exp_add, ← sub_eq_add_neg]
    rw [e]; ring
  have hI1 : Integrable (fun q => G q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)))
      (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates (hGm.mul (((measurable_from_top (f := M.lam)).comp
      hstm).mul_const d).neg.exp) (C := exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K))
      (fun q => ?_) (fun q hq => by rw [hG0 q hq, zero_mul])
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have h1 : exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [M.hlam (state q.2.1.2 q.1 q.2.2)])
    calc |G q| * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d))
        ≤ (exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K)) * 1 :=
          mul_le_mul (hGb q) h1 (exp_pos _).le (le_trans (abs_nonneg _) (hGb q))
      _ = _ := mul_one _
  have hI2 : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))
      (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates ((measurable_fst.const_mul M.ρ).neg.exp.mul
      ((hO.plan.meas.pow_const _).mul (l13_measurable_indA hA hO.plan)))
      (C := M.l13_clow ^ (-M.γ) * K) (fun q => ?_) (fun q hq => by
        rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero])
    by_cases hq : q ∈ A
    · have h := hA.dates q hq
      have hqT : q.1 ∈ Icc 0 M.T := ⟨h.1.le, by linarith [h.2]⟩
      have h1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, h.1])
      have h2 : c q.1 q.2 ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
        rpow_le_rpow_of_nonpos l13_clow_pos (hO.lo q.1 hqT q.2) (by linarith [M.hγ])
      have h3 := l13_indA_le (M := M) (c := c) (A := A) hA hd.le hK0 hO.hi q
      have h4 := l13_indA_nonneg (A := A) hO.plan q
      have h5 : 0 ≤ c q.1 q.2 ^ (-M.γ) := rpow_nonneg (hO.plan.nonneg _ _) _
      rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg h5 h4))]
      calc exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
          ≤ 1 * (M.l13_clow ^ (-M.γ) * K) :=
            mul_le_mul h1 (mul_le_mul h2 h3 h4 (rpow_nonneg l13_clow_pos.le _)) (mul_nonneg h5 h4)
              zero_le_one
        _ = _ := one_mul _
    · rw [indicator_of_notMem hq, mul_zero, mul_zero, abs_zero]
      exact mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0
  have hle : ∫ q, (G q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) -
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))
      ∂(M.pmeasI ν) ≤ 0 := by
    rw [integral_sub hI1 hI2]; linarith
  have hnull : M.pmeasI ν A = 0 := by
    refine l13_null_of_integral_nonpos (hI1.sub hI2) (fun q => ?_) hle (fun q hq => ?_)
    · simp only [Pi.sub_apply]
      rw [hdiff q]
      by_cases hq : q ∈ A
      · rw [indicator_of_mem hq]
        have : f0 q < f1 q := by rw [hAdef] at hq; exact hq.2
        exact mul_nonneg (hO.plan.nonneg _ _) (by linarith)
      · rw [indicator_of_notMem hq, zero_mul]
    · simp only [Pi.sub_apply]
      rw [hdiff q, indicator_of_mem hq]
      have hlt : f0 q < f1 q := by rw [hAdef] at hq; exact hq.2
      have h := hA.dates q hq
      exact mul_pos (hO.pos ⟨h.1.le, by linarith [h.2]⟩ q.2) (by linarith)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with q hq hq1
  by_contra hlt
  push Not at hlt
  apply hq
  rw [hAdef]
  refine ⟨hq1, ?_⟩
  rw [hf0, hf1]; exact hlt


/-! ## Step 3: the borrowing deviation -/

/-- The debt of the borrowing deviation at `σ`, at prices of date zero, is the consumption
borrowed on `(σ - d, σ]`. -/
lemma l13_integral_debt {A : Set (ℝ × (IState × Path))} {d : ℝ} (hA : M.L13MvSet d A) (hc : IsPPlan c)
    (hd : 0 ≤ d) (hK0 : 0 ≤ K) (hK : ∀ s ∈ Icc 0 M.T, ∀ p, c s p ≤ K) (σ : ℝ)
    (p : IState × Path) :
    (∫ s in (0:ℝ)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p)) -
        ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.l13_mvD A c (fun _ _ _ => 1) d s p =
      ∫ s in (σ - d)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p) := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => exp (-M.R t) * A.indicator (fun q => c q.1 q.2) (t, p) :=
    ⟨_, rfl⟩
  have hgI : ∀ u v, IntervalIntegrable g volume u v := by
    intro u v
    rw [hg]
    exact (l13_intervalIntegrable_indA hA hc hd hK0 hK p u v).continuousOn_mul
      M.continuous_R.neg.rexp.continuousOn
  have hshift : ∀ s, exp (-M.R s) * M.l13_mvD A c (fun _ _ _ => 1) d s p = g (s - d) := by
    intro s
    unfold l13_mvD; rw [hg]; simp only [mul_one]
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  have hz : ∫ t in (0 - d)..0, g t = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    rw [hg]; simp only
    rw [l13_indA_eq_zero hA (q := (t, p)) (fun h => absurd h.1 (not_lt.mpr ht.2)), mul_zero]
  have e1 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.l13_mvD A c (fun _ _ _ => 1) d s p =
      ∫ s in (0:ℝ)..σ, g (s - d) := by
    congr 1; funext s; exact hshift s
  have e0 : ∫ s in (0:ℝ)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p) =
      ∫ s in (0:ℝ)..σ, g s := by rw [hg]
  have e2 : ∫ s in (σ - d)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p) =
      ∫ s in (σ - d)..σ, g s := by rw [hg]
  rw [e1, e0, e2, intervalIntegral.integral_comp_sub_right g d,
    ← intervalIntegral.integral_add_adjacent_intervals (hgI (0 - d) 0) (hgI 0 (σ - d)), hz,
    zero_add, ← intervalIntegral.integral_add_adjacent_intervals (hgI 0 (σ - d)) (hgI (σ - d) σ)]
  ring

/-- Wealth falls at most at the rate `e^{r̂ d} K` over a period of length at most `d` in
`[0, T]`. -/
lemma l13_pw_lower_near (hO : M.L13OptB ν c K) {p : IState × Path}
    (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ) {t σ d : ℝ} (ht : 0 ≤ t)
    (htσ : t ≤ σ) (hσd : σ ≤ t + d) (hσT : σ ≤ M.T) (hd : 0 ≤ d) :
    M.pw c t p - d * exp (M.rhat * d) * K ≤ exp (-(M.R σ - M.R t)) * M.pw c σ p := by
  rw [M.pw_split ht (le_trans ht htσ) hI]
  have hint : IntervalIntegrable
      (fun s => exp (-(M.R s - M.R t)) * (M.y (state p.1.2 s p.2) - c s p)) volume t σ := by
    have h1 : IntervalIntegrable (fun s => c s p) volume t σ :=
      (hI σ (le_trans ht htσ)).mono_set (by
        rw [uIcc_of_le htσ, uIcc_of_le (le_trans ht htσ)]; exact Icc_subset_Icc ht le_rfl)
    have h2 : IntervalIntegrable (fun s => M.y (state p.1.2 s p.2)) volume t σ := by
      refine l13_intervalIntegrable_of_bdd ((measurable_from_top (f := M.y)).comp
        (measurable_state_time p.1.2 p.2)) (C := M.y true) (fun s => ?_) t σ
      show |M.y (state p.1.2 s p.2)| ≤ M.y true
      rw [abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
    have h3 : Continuous fun s => exp (-(M.R s - M.R t)) :=
      (M.continuous_R.sub continuous_const).neg.rexp
    exact (h2.sub h1).continuousOn_mul h3.continuousOn
  have hlow : ∫ s in t..σ, -(exp (M.rhat * d) * K) ≤
      ∫ s in t..σ, exp (-(M.R s - M.R t)) * (M.y (state p.1.2 s p.2) - c s p) := by
    refine intervalIntegral.integral_mono_on htσ intervalIntegrable_const hint (fun s hs => ?_)
    have hsT : s ∈ Icc 0 M.T := ⟨le_trans ht hs.1, le_trans hs.2 hσT⟩
    have h1 : exp (-(M.R s - M.R t)) ≤ exp (M.rhat * d) := by
      refine exp_le_exp.mpr ?_
      have := M.R_lip s t
      rw [abs_le] at this
      have h2 : |s - t| ≤ d := by rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      have h3 : M.rhat * |s - t| ≤ M.rhat * d := mul_le_mul_of_nonneg_left h2 M.rhat_nonneg
      linarith [this.1]
    have hc := hO.hi s hsT p
    have hc0 := hO.plan.nonneg s p
    have hy := M.y_nonneg (state p.1.2 s p.2)
    have he := exp_pos (-(M.R s - M.R t))
    nlinarith [mul_le_mul h1 hc hc0 (exp_pos _).le]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have : (σ - t) * (exp (M.rhat * d) * K) ≤ d * (exp (M.rhat * d) * K) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (exp_pos _).le hO.K_pos.le)
  nlinarith

set_option maxHeartbeats 4000000 in
-- the first order condition of the borrowing deviation elaborates slowly
/-- **The first order condition of the borrowing deviation.** Where wealth is at least `2η`,
borrowing `ε c` at `t` and repaying at `t + d` is feasible when `d e^{r̂ d} K ≤ η`. -/
theorem l13_foc_borrow [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) {d : ℝ} (hd : 0 < d)
    {A : Set (ℝ × (IState × Path))} (hA : M.L13MvSet d A) {η : ℝ} (hη : 0 < η)
    (hAw : ∀ q ∈ A, 2 * η ≤ M.pw c q.1 q.2) (hdη : d * exp (M.rhat * d) * K ≤ η) :
    ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
        ∂(M.pmeasI ν) ≤
      ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2)
        ∂(M.pmeasI ν) := by
  have hK0 := hO.K_pos.le
  obtain ⟨S, hS⟩ : ∃ S, S = K * exp (M.rhat * d) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hmvle : ∀ s p, M.l13_mvD A c (fun _ _ _ => 1) d s p ≤ S := fun s p => by
    rw [hS]; exact l13_mvD_le hA l13_weight_one hd.le hK0 hO.hi s p hO.plan
  have hcγ : ∀ q : ℝ × (IState × Path), q.1 ∈ Icc 0 M.T → c q.1 q.2 ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
    fun q hq => rpow_le_rpow_of_nonpos l13_clow_pos (hO.lo q.1 hq q.2) (by linarith [M.hγ])
  have hexp1 : ∀ q : ℝ × (IState × Path), q.1 ∈ Icc 0 M.T → exp (-(M.ρ * q.1)) ≤ 1 :=
    fun q hq => exp_le_one_iff.mpr (by nlinarith [M.hρ, hq.1])
  have hcm : Measurable fun q : ℝ × (IState × Path) => c q.1 q.2 ^ (-M.γ) :=
    hO.plan.meas.pow_const _
  have hem : Measurable fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) :=
    (measurable_fst.const_mul M.ρ).neg.exp
  have hI2 : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2))
      (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates (hem.mul (hcm.mul (l13_measurable_mvD hA hO.plan l13_weight_one)))
      (C := M.l13_clow ^ (-M.γ) * S) (fun q => ?_) (fun q hq => ?_)
    · by_cases hq : q.1 ∈ Icc 0 M.T
      · rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _)
          (l13_mvD_nonneg hO.plan l13_weight_one _ _)))]
        calc exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2)
            ≤ 1 * (M.l13_clow ^ (-M.γ) * S) :=
              mul_le_mul (hexp1 q hq) (mul_le_mul (hcγ q hq) (hmvle _ _)
                (l13_mvD_nonneg hO.plan l13_weight_one _ _) (rpow_nonneg l13_clow_pos.le _))
                (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _)
                  (l13_mvD_nonneg hO.plan l13_weight_one _ _)) zero_le_one
          _ = _ := one_mul _
      · rw [l13_mvD_eq_zero hA (fun h => hq ⟨by linarith [h.1], h.2⟩), mul_zero, mul_zero,
          abs_zero]
        exact mul_nonneg (rpow_nonneg l13_clow_pos.le _) hS0
    · rw [l13_mvD_eq_zero hA (fun h => hq ⟨by linarith [h.1], h.2⟩), mul_zero, mul_zero]
  have hI1 : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))
      (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates (hem.mul (hcm.mul (l13_measurable_indA hA hO.plan)))
      (C := M.l13_clow ^ (-M.γ) * K) (fun q => ?_) (fun q hq => ?_)
    · by_cases hq : q.1 ∈ Icc 0 M.T
      · rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _)
          (l13_indA_nonneg hO.plan _)))]
        calc exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
            ≤ 1 * (M.l13_clow ^ (-M.γ) * K) :=
              mul_le_mul (hexp1 q hq) (mul_le_mul (hcγ q hq) (l13_indA_le hA hd.le hK0 hO.hi q)
                (l13_indA_nonneg hO.plan _) (rpow_nonneg l13_clow_pos.le _))
                (mul_nonneg (rpow_nonneg (hO.plan.nonneg _ _) _) (l13_indA_nonneg hO.plan _))
                zero_le_one
          _ = _ := one_mul _
      · rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero,
          abs_zero]
        exact mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0
    · rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero]
  obtain ⟨I1, hI1d⟩ : ∃ I, I = ∫ q, exp (-(M.ρ * q.1)) *
      (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q) ∂(M.pmeasI ν) := ⟨_, rfl⟩
  obtain ⟨I2, hI2d⟩ : ∃ I, I = ∫ q, exp (-(M.ρ * q.1)) *
      (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2) ∂(M.pmeasI ν) := ⟨_, rfl⟩
  rw [← hI1d, ← hI2d]
  -- the inequality for each small `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε * S ≤ M.l13_clow / 2 →
      ε * (d * exp (M.rhat * d) * K) ≤ exp (-(M.rhat * d)) * η →
      (1 + ε) ^ (-M.γ) * I1 ≤ (1 - ε * S / M.l13_clow) ^ (-M.γ) * I2 := by
    intro ε hε0 hε1 hεS hεη
    have hnn : ∀ s p, 0 ≤ M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε) s p := by
      intro s p
      unfold l13_mvDev
      have h3 := l13_indA_nonneg (A := A) hO.plan (s, p)
      by_cases hs : s ∈ Ioc d M.T
      · have hsT : s ∈ Icc 0 M.T := ⟨by linarith [hs.1], hs.2⟩
        have h4 := hO.lo s hsT p
        have h6 := hmvle s p
        have h7 : ε * M.l13_mvD A c (fun _ _ _ => 1) d s p ≤ ε * S :=
          mul_le_mul_of_nonneg_left h6 hε0.le
        have := l13_clow_pos (M := M)
        nlinarith [mul_nonneg hε0.le h3]
      · rw [l13_mvD_eq_zero hA hs]
        nlinarith [mul_nonneg hε0.le h3, hO.plan.nonneg s p]
    have hP := l13_isPPlan_mvDev hA hO.plan l13_weight_one hd.le hnn
    have hb : ∀ s ∈ Icc 0 M.T, ∀ p, M.l13_clow / 2 ≤ M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε) s p ∧
        M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε) s p ≤ 2 * K := by
      intro s hs p
      unfold l13_mvDev
      have h1 := l13_indA_le_self (A := A) hO.plan (s, p)
      have h2 := l13_mvD_nonneg (M := M) (A := A) (d := d) hO.plan l13_weight_one s p
      have h3 := l13_indA_nonneg (A := A) hO.plan (s, p)
      have h4 := hO.lo s hs p
      have h5 := hO.hi s hs p
      have h7 : ε * M.l13_mvD A c (fun _ _ _ => 1) d s p ≤ ε * S :=
        mul_le_mul_of_nonneg_left (hmvle s p) hε0.le
      have h8 : ε * A.indicator (fun q => c q.1 q.2) (s, p) ≤ ε * c s p :=
        mul_le_mul_of_nonneg_left h1 hε0.le
      have h9 : ε * c s p ≤ 1 / 2 * c s p := mul_le_mul_of_nonneg_right hε1 (hO.plan.nonneg s p)
      constructor <;> nlinarith [mul_nonneg hε0.le h2]
    obtain ⟨hiP, hpP⟩ := l13_integrable_prun_mvDev hO hA l13_weight_one hd.le (by
      have := l13_clow_pos (M := M); linarith) hb
    have hF : M.PFeasI ν (M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε)) := by
      filter_upwards [hO.feas] with p hp
      intro σ hσ
      refine ⟨?_, ?_⟩
      · exact ((hp σ hσ).1.add ((l13_intervalIntegrable_indA hA hO.plan hd.le hK0 hO.hi p 0 σ).const_mul
          ε)).add ((l13_intervalIntegrable_mvD hA hO.plan l13_weight_one hd.le hK0 hO.hi p 0 σ).const_mul
          (-ε))
      · rw [l13_pw_mvDev hA hO.plan l13_weight_one hd.le hK0 hO.hi (hp σ hσ).1]
        have hdebt := l13_integral_debt hA hO.plan hd.le hK0 hO.hi σ p
        have e : ε * (∫ s in (0:ℝ)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p)) +
            -ε * ∫ s in (0:ℝ)..σ, exp (-M.R s) * M.l13_mvD A c (fun _ _ _ => 1) d s p =
            ε * ∫ s in (σ - d)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p) := by
          rw [← hdebt]; ring
        rw [e]
        by_cases hex : ∃ t ∈ Ioc (σ - d) σ, (t, p) ∈ A
        · obtain ⟨t, ht, htA⟩ := hex
          have htd := hA.dates _ htA
          have hw2 := hAw _ htA
          have hσT : σ ≤ M.T := by linarith [ht.1, htd.2]
          have hlow := l13_pw_lower_near hO (fun s hs => (hp s hs).1) htd.1.le ht.2
            (by linarith [ht.1]) hσT hd.le
          simp only at hw2 hlow
          have hR : exp (-(M.rhat * d)) ≤ exp (M.R σ - M.R t) := by
            refine exp_le_exp.mpr ?_
            have := M.R_lip σ t
            rw [abs_le] at this
            have h2 : |σ - t| ≤ d := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
            have h3 : M.rhat * |σ - t| ≤ M.rhat * d := mul_le_mul_of_nonneg_left h2 M.rhat_nonneg
            linarith [this.1]
          have hpw : exp (-(M.rhat * d)) * η ≤ M.pw c σ p := by
            have h1 : η ≤ exp (-(M.R σ - M.R t)) * M.pw c σ p := by linarith
            have h2 : exp (M.R σ - M.R t) * exp (-(M.R σ - M.R t)) = 1 := by
              rw [← exp_add]; simp
            have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (M.R σ - M.R t)).le
            rw [← mul_assoc, h2, one_mul] at h3
            exact le_trans (mul_le_mul_of_nonneg_right hR hη.le) h3
          -- the debt is at most `d e^{r̂ d} K`
          have hdebt2 : exp (M.R σ) * ∫ s in (σ - d)..σ, exp (-M.R s) *
              A.indicator (fun q => c q.1 q.2) (s, p) ≤ d * exp (M.rhat * d) * K := by
            rw [← intervalIntegral.integral_const_mul]
            have hb2 : ∫ s in (σ - d)..σ, exp (M.R σ) * (exp (-M.R s) *
                A.indicator (fun q => c q.1 q.2) (s, p)) ≤
                ∫ s in (σ - d)..σ, exp (M.rhat * d) * K := by
              refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const
                (fun s hs => ?_)
              · exact ((l13_intervalIntegrable_indA hA hO.plan hd.le hK0 hO.hi p (σ - d) σ).continuousOn_mul
                  M.continuous_R.neg.rexp.continuousOn).const_mul _
              · have h1 : exp (M.R σ) * exp (-M.R s) ≤ exp (M.rhat * d) := by
                  rw [← exp_add]
                  refine exp_le_exp.mpr ?_
                  have := M.R_lip σ s
                  rw [abs_le] at this
                  have h2 : |σ - s| ≤ d := by
                    rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
                  have h3 : M.rhat * |σ - s| ≤ M.rhat * d :=
                    mul_le_mul_of_nonneg_left h2 M.rhat_nonneg
                  linarith [this.2]
                rw [← mul_assoc]
                exact mul_le_mul h1 (l13_indA_le hA hd.le hK0 hO.hi _) (l13_indA_nonneg hO.plan _)
                  (exp_pos _).le
            rw [intervalIntegral.integral_const, smul_eq_mul] at hb2
            have e2 : (σ - (σ - d)) * (exp (M.rhat * d) * K) = d * exp (M.rhat * d) * K := by ring
            linarith
          have habar := M.habar
          have := mul_le_mul_of_nonneg_left hdebt2 hε0.le
          nlinarith
        · push Not at hex
          have hz : ∫ s in (σ - d)..σ, exp (-M.R s) * A.indicator (fun q => c q.1 q.2) (s, p) =
              0 := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
            rw [indicator_of_notMem (hex s hs), mul_zero]
          rw [hz, mul_zero, mul_zero, sub_zero]
          exact (hp σ hσ).2
    have hopt := M.integral_prun_le_of_opt hO.fin hO.opt hP hF hpP hiP
    obtain ⟨hpc, hic⟩ := M.JI_ne_bot hO.fin
    have hεS' : ε * S < M.l13_clow := by have := l13_clow_pos (M := M); linarith
    have hpt : ∀ q : ℝ × (IState × Path),
        ε * ((1 + ε) ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
          (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)) -
          (1 - ε * S / M.l13_clow) ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
          (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2))) ≤
        M.prun (M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε)) q - M.prun c q := by
      intro q
      by_cases hq : q.1 ∈ Icc 0 M.T
      · have h := l13_util_borrow_ge M.hγ l13_clow_pos (hO.lo q.1 hq q.2)
          (l13_indA_nonneg (A := A) hO.plan q) (l13_indA_le_self (A := A) hO.plan q)
          (l13_mvD_nonneg (M := M) (A := A) (d := d) hO.plan l13_weight_one q.1 q.2) (hmvle q.1 q.2) hε0
          hεS'
        have he := exp_pos (-(M.ρ * q.1))
        have e : M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε) q.1 q.2 = c q.1 q.2 +
            ε * A.indicator (fun q => c q.1 q.2) q - ε * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2 := by
          unfold l13_mvDev; ring
        unfold prun
        rw [e]
        have := mul_le_mul_of_nonneg_left h he.le
        nlinarith
      · rw [l13_mvD_eq_zero hA (fun h => hq ⟨by linarith [h.1], h.2⟩),
          l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩)]
        unfold prun
        rw [l13_mvDev_eq_of_not_mem hA hq hd.le]
        simp
    have hL : Integrable (fun q : ℝ × (IState × Path) =>
        ε * ((1 + ε) ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
          (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)) -
          (1 - ε * S / M.l13_clow) ^ (-M.γ) * (exp (-(M.ρ * q.1)) *
          (c q.1 q.2 ^ (-M.γ) * M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2)))) (M.pmeasI ν) :=
      ((hI1.const_mul _).sub (hI2.const_mul _)).const_mul ε
    have hR : Integrable (fun q => M.prun (M.l13_mvDev A c (fun _ _ _ => 1) d ε (-ε)) q - M.prun c q)
        (M.pmeasI ν) := hiP.sub hic
    have hint := integral_mono hL hR hpt
    rw [integral_const_mul, integral_sub (hI1.const_mul _) (hI2.const_mul _),
      integral_const_mul, integral_const_mul, integral_sub hiP hic, ← hI1d, ← hI2d] at hint
    have : ε * ((1 + ε) ^ (-M.γ) * I1 - (1 - ε * S / M.l13_clow) ^ (-M.γ) * I2) ≤ 0 := by linarith
    rcases mul_nonpos_iff.mp this with ⟨_, h4⟩ | ⟨h4, _⟩
    · linarith
    · linarith
  -- let `ε → 0`
  obtain ⟨ε0, hε0d⟩ : ∃ ε0 : ℝ, ε0 = min (1 / 2) (min (M.l13_clow / (2 * (S + 1)))
      (exp (-(M.rhat * d)) * η / (d * exp (M.rhat * d) * K + 1))) := ⟨_, rfl⟩
  have hdeK : 0 ≤ d * exp (M.rhat * d) * K := by positivity
  have hε0pos : 0 < ε0 := by
    rw [hε0d]
    have := l13_clow_pos (M := M)
    refine lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε0a : ε0 ≤ 1 / 2 := by rw [hε0d]; exact min_le_left _ _
  have hε0b : ε0 * S ≤ M.l13_clow / 2 := by
    have h1 : ε0 ≤ M.l13_clow / (2 * (S + 1)) := by
      rw [hε0d]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : M.l13_clow / (2 * (S + 1)) * S ≤ M.l13_clow / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := l13_clow_pos (M := M)
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 hS0) h2
  have hε0c : ε0 * (d * exp (M.rhat * d) * K) ≤ exp (-(M.rhat * d)) * η := by
    have h1 : ε0 ≤ exp (-(M.rhat * d)) * η / (d * exp (M.rhat * d) * K + 1) := by
      rw [hε0d]; exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : exp (-(M.rhat * d)) * η / (d * exp (M.rhat * d) * K + 1) *
        (d * exp (M.rhat * d) * K) ≤ exp (-(M.rhat * d)) * η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_pos (exp_pos (-(M.rhat * d))) hη
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right h1 hdeK) h2
  have h1 := l13_tendsto_rpow_one_add (k := ε0) (γ := M.γ)
  have h2 := l13_tendsto_rpow_one_add (k := -(ε0 * S / M.l13_clow)) (γ := M.γ)
  have hlim1 : Tendsto (fun n : ℕ => (1 + ε0 * (1 / 2 * (1 / ((n:ℝ) + 1)))) ^ (-M.γ) * I1)
      atTop (𝓝 (1 * I1)) := h1.mul_const I1
  have hlim2 : Tendsto (fun n : ℕ =>
      (1 - ε0 * (1 / 2 * (1 / ((n:ℝ) + 1))) * S / M.l13_clow) ^ (-M.γ) * I2)
      atTop (𝓝 (1 * I2)) := by
    refine (h2.congr fun n => ?_).mul_const I2
    congr 1; ring
  rw [one_mul] at hlim1 hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n => ?_)
  have hpos : 0 < 1 / 2 * (1 / ((n:ℝ) + 1)) := by positivity
  have hle1 : 1 / 2 * (1 / ((n:ℝ) + 1)) ≤ 1 := by
    have : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  have hεn : ε0 * (1 / 2 * (1 / ((n:ℝ) + 1))) ≤ ε0 := by
    calc ε0 * (1 / 2 * (1 / ((n:ℝ) + 1))) ≤ ε0 * 1 := mul_le_mul_of_nonneg_left hle1 hε0pos.le
      _ = ε0 := mul_one _
  exact key _ (mul_pos hε0pos hpos) (le_trans hεn hε0a)
    (le_trans (mul_le_mul_of_nonneg_right hεn hS0) hε0b)
    (le_trans (mul_le_mul_of_nonneg_right hεn hdeK) hε0c)


set_option maxHeartbeats 2000000 in
-- the assembly of the reverse Euler inequality elaborates slowly
/-- **Step 3 of the proof of Lemma 13: the reverse Euler inequality above the limit.** If
`d e^{r̂ d} K ≤ η`, then for almost every date `t ∈ (0, T - d]` and household with wealth at
least `2η`, with `j` the state at `t` and `c̃` the consumption at `t + d` along the path without a
switch after `t`,
`e^{-ρ t} c(t)^{-γ} ≤ e^{-ρ (t+d) + R(t, t+d)} (e^{-λ_j d} c̃^{-γ} + (1 - e^{-λ_j d}) c̲^{-γ})`. -/
theorem l13_euler_le (htail : M.Tail) [IsProbabilityMeasure ν] (hO : M.L13OptB ν c K) {d : ℝ}
    (hd : 0 < d) (hdT : d ≤ M.T) {η : ℝ} (hη : 0 < η) (hdη : d * exp (M.rhat * d) * K ≤ η) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Ioc 0 (M.T - d) → 2 * η ≤ M.pw c q.1 q.2 →
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) ≤
        exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) *
          (exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) * M.l13_calmC c d q ^ (-M.γ) +
            (1 - exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d))) * M.l13_clow ^ (-M.γ)) := by
  have hK0 := hO.K_pos.le
  have hstm := l13_measurable_state_dates
  have hcm1 : Measurable fun q : ℝ × (IState × Path) => M.l13_calmC c d q ^ (-M.γ) :=
    (l13_measurable_calmC (M := M) hO.plan.meas d).pow_const _
  have hEm : Measurable fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) :=
    (((measurable_fst.add_const d).const_mul M.ρ).neg.add
      ((M.continuous_R.measurable.comp (measurable_fst.add_const d)).sub
        (M.continuous_R.measurable.comp measurable_fst))).exp
  have hLm : Measurable fun q : ℝ × (IState × Path) =>
      exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) :=
    (((measurable_from_top (f := M.lam)).comp hstm).mul_const d).neg.exp
  obtain ⟨f2, hf2⟩ : ∃ f2 : ℝ × (IState × Path) → ℝ, f2 = fun q =>
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) *
        (exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) * M.l13_calmC c d q ^ (-M.γ) +
          (1 - exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d))) * M.l13_clow ^ (-M.γ)) := ⟨_, rfl⟩
  obtain ⟨f0, hf0⟩ : ∃ f0 : ℝ × (IState × Path) → ℝ, f0 = fun q =>
      exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ) := ⟨_, rfl⟩
  have hf2m : Measurable f2 := by
    rw [hf2]
    exact hEm.mul ((hLm.mul hcm1).add ((measurable_const.sub hLm).mul measurable_const))
  have hf0m : Measurable f0 := by
    rw [hf0]
    exact (measurable_fst.const_mul M.ρ).neg.exp.mul (hO.plan.meas.pow_const _)
  have hpwm := M.measurable_pw_joint hO.plan.meas
  obtain ⟨A, hAdef⟩ : ∃ A : Set (ℝ × (IState × Path)), A =
      {q | q.1 ∈ Ioc 0 (M.T - d) ∧ 2 * η ≤ M.pw c q.1 q.2 ∧ f2 q < f0 q} := ⟨_, rfl⟩
  have hA : M.L13MvSet d A := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hAdef]
      exact (measurableSet_Ioc.preimage measurable_fst).inter
        ((measurableSet_le measurable_const hpwm).inter (measurableSet_lt hf2m hf0m))
    · intro τ hτ x ω ω' hn hn' hs
      have e0 : f0 (τ, (x, ω)) = f0 (τ, (x, ω')) := by
        rw [hf0]; simp only; rw [hO.plan.adapted τ hτ x ω ω' hn hn' hs]
      have e2 : f2 (τ, (x, ω)) = f2 (τ, (x, ω')) := by
        rw [hf2]; simp only
        rw [state_eq_of_sameHist hs ⟨hτ, le_rfl⟩ x.2,
          l13_calmC_adapted hO.plan hd.le hτ x hn hn' hs]
      have ew : M.pw c τ (x, ω) = M.pw c τ (x, ω') :=
        M.pw_adapted hO.plan hτ x hn hn' hs
      rw [hAdef]; simp only [mem_ofPred_eq, e0, e2, ew]
    · intro q hq; rw [hAdef] at hq; exact hq.1
  have hAw : ∀ q ∈ A, 2 * η ≤ M.pw c q.1 q.2 := fun q hq => by
    rw [hAdef] at hq; exact hq.2.1
  have hfoc := l13_foc_borrow hO hd hA hη hAw hdη
  have e1 : ∫ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) *
      M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2) ∂(M.pmeasI ν) =
      ∫ q, (exp (-(M.ρ * q.1)) * c q.1 q.2 ^ (-M.γ)) *
        M.l13_mvD A c (fun _ _ _ => 1) d q.1 q.2 ∂(M.pmeasI ν) := by
    congr 1; funext q; ring
  rw [e1, l13_integral_mvD_shift hA hd.le] at hfoc
  simp only [mul_one] at hfoc
  -- consumption at `t + d` along the paths without and with a switch
  have hcalm : ∀ q : ℝ × (IState × Path), q ∈ A → M.l13_clow ≤ M.l13_calmC c d q := by
    intro q hq
    have h := hA.dates q hq
    exact hO.lo _ ⟨by linarith [h.1], by linarith [h.2]⟩ _
  obtain ⟨G1, hG1⟩ : ∃ G : ℝ × (IState × Path) → ℝ, G = fun q =>
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * M.l13_calmC c d q ^ (-M.γ) *
        A.indicator (fun q => c q.1 q.2) q := ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G : ℝ × (IState × Path) → ℝ, G = fun q =>
      exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * M.l13_clow ^ (-M.γ) *
        A.indicator (fun q => c q.1 q.2) q := ⟨_, rfl⟩
  have hEb : ∀ q ∈ A, exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) ≤
      exp (M.rhat * d) := by
    intro q hq
    have h := hA.dates q hq
    refine exp_le_exp.mpr ?_
    have := M.R_lip (q.1 + d) q.1
    rw [abs_le, show q.1 + d - q.1 = d by ring, abs_of_nonneg hd.le] at this
    nlinarith [M.hρ, h.1, M.rhat_nonneg]
  have hGb : ∀ (G : ℝ × (IState × Path) → ℝ) (f : ℝ × (IState × Path) → ℝ),
      (∀ q, G q = exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * f q *
        A.indicator (fun q => c q.1 q.2) q) → (∀ q ∈ A, 0 ≤ f q ∧ f q ≤ M.l13_clow ^ (-M.γ)) →
      ∀ q, |G q| ≤ exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K) := by
    intro G f hG hf q
    rw [hG q]
    by_cases hq : q ∈ A
    · have h3 := l13_indA_le (M := M) (c := c) (A := A) hA hd.le hK0 hO.hi q
      have h4 := l13_indA_nonneg (A := A) hO.plan q
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (hf q hq).1) h4)]
      calc exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * f q *
            A.indicator (fun q => c q.1 q.2) q
          ≤ exp (M.rhat * d) * M.l13_clow ^ (-M.γ) * K :=
            mul_le_mul (mul_le_mul (hEb q hq) (hf q hq).2 (hf q hq).1 (exp_pos _).le) h3 h4
              (mul_nonneg (exp_pos _).le (rpow_nonneg l13_clow_pos.le _))
        _ = _ := by ring
    · rw [indicator_of_notMem hq, mul_zero, abs_zero]
      exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0)
  have hG1b := hGb G1 (fun q => M.l13_calmC c d q ^ (-M.γ)) (fun q => by rw [hG1])
    (fun q hq => ⟨rpow_nonneg (le_trans l13_clow_pos.le (hcalm q hq)) _,
      rpow_le_rpow_of_nonpos l13_clow_pos (hcalm q hq) (by linarith [M.hγ])⟩)
  have hG2b := hGb G2 (fun _ => M.l13_clow ^ (-M.γ)) (fun q => by rw [hG2])
    (fun q _ => ⟨rpow_nonneg l13_clow_pos.le _, le_rfl⟩)
  have hG0 : ∀ (G : ℝ × (IState × Path) → ℝ) (f : ℝ × (IState × Path) → ℝ),
      (∀ q, G q = exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * f q *
        A.indicator (fun q => c q.1 q.2) q) → ∀ q, q.1 ∉ Icc 0 M.T → G q = 0 := by
    intro G f hG q hq
    rw [hG q, l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero]
  have hind_ad : ∀ τ, 0 ≤ τ → ∀ x ω ω', Nice ω → Nice ω' → SameHist τ ω ω' →
      A.indicator (fun q => c q.1 q.2) (τ, (x, ω)) =
        A.indicator (fun q => c q.1 q.2) (τ, (x, ω')) := by
    intro τ hτ x ω ω' hn hn' hs
    have hiff := hA.adapted τ hτ x ω ω' hn hn' hs
    by_cases hq : (τ, (x, ω)) ∈ A
    · rw [indicator_of_mem hq, indicator_of_mem (hiff.mp hq)]
      exact hO.plan.adapted τ hτ x ω ω' hn hn' hs
    · rw [indicator_of_notMem hq, indicator_of_notMem (fun h => hq (hiff.mpr h))]
  have hG1m : Measurable G1 := by rw [hG1]; exact (hEm.mul hcm1).mul (l13_measurable_indA hA hO.plan)
  have hG2m : Measurable G2 := by
    rw [hG2]; exact (hEm.mul measurable_const).mul (l13_measurable_indA hA hO.plan)
  have hmk1 := l13_integral_nsw_dates (M := M) (ν := ν) hd.le hG1m hG1b
    (hG0 G1 _ (fun q => by rw [hG1])) (by
      intro τ hτ x ω ω' hn hn' hs
      rw [hG1]; simp only
      rw [l13_calmC_adapted hO.plan hd.le hτ x hn hn' hs, hind_ad τ hτ x ω ω' hn hn' hs])
  have hmk2 := l13_integral_nsw_dates (M := M) (ν := ν) hd.le hG2m hG2b
    (hG0 G2 _ (fun q => by rw [hG2])) (by
      intro τ hτ x ω ω' hn hn' hs
      rw [hG2]; simp only
      rw [hind_ad τ hτ x ω ω' hn hn' hs])
  -- integrability
  have hnm : Measurable fun q : ℝ × (IState × Path) => l13_nsw q.1 (q.1 + d) q.2.2 := by
    have := l13_measurable_nsw.comp ((measurable_fst : Measurable fun q : ℝ × (IState × Path) => q.1).prodMk
      ((measurable_fst.add_const d).prodMk measurable_snd.snd))
    simpa only [Function.comp_def] using this
  have hbdd : ∀ (G g : ℝ × (IState × Path) → ℝ), Measurable G → Measurable g →
      (∀ q, |G q| ≤ exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K)) → (∀ q, 0 ≤ g q ∧ g q ≤ 1) →
      (∀ q, q.1 ∉ Icc 0 M.T → G q = 0) → Integrable (fun q => G q * g q) (M.pmeasI ν) := by
    intro G g hGm hgm hGb' hg hG0'
    refine l13_integrable_of_bdd_dates (hGm.mul hgm) (C := exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K))
      (fun q => ?_) (fun q hq => by rw [hG0' q hq, zero_mul])
    rw [abs_mul, abs_of_nonneg (hg q).1]
    calc |G q| * g q ≤ (exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K)) * 1 :=
          mul_le_mul (hGb' q) (hg q).2 (hg q).1 (le_trans (abs_nonneg _) (hGb' q))
      _ = _ := mul_one _
  have hlam01 : ∀ q : ℝ × (IState × Path), 0 ≤ exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) ∧
      exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) ≤ 1 := fun q =>
    ⟨(exp_pos _).le, exp_le_one_iff.mpr (by nlinarith [M.hlam (state q.2.1.2 q.1 q.2.2)])⟩
  have hG1n := hbdd G1 _ hG1m hnm hG1b (fun q => ⟨l13_nsw_nonneg _ _ _, l13_nsw_le_one _ _ _⟩)
    (hG0 G1 _ (fun q => by rw [hG1]))
  have hG2n := hbdd G2 _ hG2m hnm hG2b (fun q => ⟨l13_nsw_nonneg _ _ _, l13_nsw_le_one _ _ _⟩)
    (hG0 G2 _ (fun q => by rw [hG2]))
  have hG1l := hbdd G1 _ hG1m hLm hG1b hlam01 (hG0 G1 _ (fun q => by rw [hG1]))
  have hG2l := hbdd G2 _ hG2m hLm hG2b hlam01 (hG0 G2 _ (fun q => by rw [hG2]))
  have hG2i : Integrable (fun q => G2 q) (M.pmeasI ν) := by
    have := hbdd G2 _ hG2m measurable_const hG2b (fun _ => ⟨zero_le_one, le_rfl⟩)
      (hG0 G2 _ (fun q => by rw [hG2]))
    simpa only [mul_one] using this
  have hsubn : Integrable (fun q => G2 q - G2 q * l13_nsw q.1 (q.1 + d) q.2.2) (M.pmeasI ν) :=
    hG2i.sub hG2n
  have hsubl : Integrable (fun q => G2 q - G2 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)))
      (M.pmeasI ν) := hG2i.sub hG2l
  -- the bound on the consumption at `t + d`
  have hRHS : ∫ q, (exp (-(M.ρ * (q.1 + d))) * c (q.1 + d) q.2 ^ (-M.γ)) *
      (exp (M.R (q.1 + d) - M.R q.1) * A.indicator (fun q => c q.1 q.2) q) ∂(M.pmeasI ν) ≤
      ∫ q, (G1 q * l13_nsw q.1 (q.1 + d) q.2.2 + (G2 q - G2 q * l13_nsw q.1 (q.1 + d) q.2.2))
        ∂(M.pmeasI ν) := by
    refine integral_mono_ae ?_ (hG1n.add hsubn) ?_
    · refine l13_integrable_of_bdd_dates ?_ (C := exp (M.rhat * d) * (M.l13_clow ^ (-M.γ) * K))
        (fun q => ?_) (fun q hq => ?_)
      · exact ((measurable_fst.add_const d).const_mul M.ρ).neg.exp.mul
          ((hO.plan.meas.comp ((measurable_fst.add_const d).prodMk measurable_snd)).pow_const _)
          |>.mul (((M.continuous_R.measurable.comp (measurable_fst.add_const d)).sub
            (M.continuous_R.measurable.comp measurable_fst)).exp.mul (l13_measurable_indA hA hO.plan))
      · by_cases hq : q ∈ A
        · have h := hA.dates q hq
          have hqT : q.1 + d ∈ Icc 0 M.T := ⟨by linarith [h.1], by linarith [h.2]⟩
          have h3 := l13_indA_le (M := M) (c := c) (A := A) hA hd.le hK0 hO.hi q
          have h4 := l13_indA_nonneg (A := A) hO.plan q
          have h5 : c (q.1 + d) q.2 ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
            rpow_le_rpow_of_nonpos l13_clow_pos (hO.lo _ hqT q.2) (by linarith [M.hγ])
          have h6 : 0 ≤ c (q.1 + d) q.2 ^ (-M.γ) := rpow_nonneg (hO.plan.nonneg _ _) _
          have e : (exp (-(M.ρ * (q.1 + d))) * c (q.1 + d) q.2 ^ (-M.γ)) *
              (exp (M.R (q.1 + d) - M.R q.1) * A.indicator (fun q => c q.1 q.2) q) =
              exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * c (q.1 + d) q.2 ^ (-M.γ) *
                A.indicator (fun q => c q.1 q.2) q := by
            rw [exp_add]; ring
          rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le h6) h4)]
          calc exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * c (q.1 + d) q.2 ^ (-M.γ) *
                A.indicator (fun q => c q.1 q.2) q
              ≤ exp (M.rhat * d) * M.l13_clow ^ (-M.γ) * K :=
                mul_le_mul (mul_le_mul (hEb q hq) h5 h6 (exp_pos _).le) h3 h4
                  (mul_nonneg (exp_pos _).le (rpow_nonneg l13_clow_pos.le _))
            _ = _ := by ring
        · rw [indicator_of_notMem hq, mul_zero, mul_zero, abs_zero]
          exact mul_nonneg (exp_pos _).le (mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0)
      · rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero]
    · filter_upwards [st_ae_pmeasI_of_ae (M.lk_ae_nice ν)] with q hq
      have e : (exp (-(M.ρ * (q.1 + d))) * c (q.1 + d) q.2 ^ (-M.γ)) *
          (exp (M.R (q.1 + d) - M.R q.1) * A.indicator (fun q => c q.1 q.2) q) =
          exp (-(M.ρ * (q.1 + d)) + (M.R (q.1 + d) - M.R q.1)) * c (q.1 + d) q.2 ^ (-M.γ) *
            A.indicator (fun q => c q.1 q.2) q := by
        rw [exp_add]; ring
      rw [e, hG1, hG2]; simp only
      by_cases hqA : q ∈ A
      · have h := hA.dates q hqA
        have h4 := l13_indA_nonneg (A := A) hO.plan q
        by_cases hns : l13_nsw q.1 (q.1 + d) q.2.2 = 1
        · rw [hns, l13_calmC_eq hO.plan hd.le hdT h.1.le hq hns]
          simp only [Prod.mk.eta]; ring_nf; exact le_rfl
        · have h0 : l13_nsw q.1 (q.1 + d) q.2.2 = 0 := l13_nsw_eq_zero_of_ne_one hns
          rw [h0]
          have hqT : q.1 + d ∈ Icc 0 M.T := ⟨by linarith [h.1], by linarith [h.2]⟩
          have h5 : c (q.1 + d) q.2 ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
            rpow_le_rpow_of_nonpos l13_clow_pos (hO.lo _ hqT q.2) (by linarith [M.hγ])
          have := mul_le_mul_of_nonneg_left h5 (exp_pos (-(M.ρ * (q.1 + d)) +
            (M.R (q.1 + d) - M.R q.1))).le
          nlinarith
      · rw [indicator_of_notMem hqA]; simp
  rw [integral_add hG1n hsubn, integral_sub hG2i hG2n, hmk1, hmk2] at hRHS
  -- the integrand is `1_A c (f₀ - f₂) ≥ 0`, positive on `A`
  have hI0 : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q))
      (M.pmeasI ν) := by
    refine l13_integrable_of_bdd_dates ((measurable_fst.const_mul M.ρ).neg.exp.mul
      ((hO.plan.meas.pow_const _).mul (l13_measurable_indA hA hO.plan)))
      (C := M.l13_clow ^ (-M.γ) * K) (fun q => ?_) (fun q hq => by
        rw [l13_indA_eq_zero hA (fun h => hq ⟨h.1.le, by linarith [h.2]⟩), mul_zero, mul_zero])
    by_cases hq : q ∈ A
    · have h := hA.dates q hq
      have hqT : q.1 ∈ Icc 0 M.T := ⟨h.1.le, by linarith [h.2]⟩
      have h1 : exp (-(M.ρ * q.1)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M.hρ, h.1])
      have h2 : c q.1 q.2 ^ (-M.γ) ≤ M.l13_clow ^ (-M.γ) :=
        rpow_le_rpow_of_nonpos l13_clow_pos (hO.lo q.1 hqT q.2) (by linarith [M.hγ])
      have h3 := l13_indA_le (M := M) (c := c) (A := A) hA hd.le hK0 hO.hi q
      have h4 := l13_indA_nonneg (A := A) hO.plan q
      have h5 : 0 ≤ c q.1 q.2 ^ (-M.γ) := rpow_nonneg (hO.plan.nonneg _ _) _
      rw [abs_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg h5 h4))]
      calc exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q)
          ≤ 1 * (M.l13_clow ^ (-M.γ) * K) :=
            mul_le_mul h1 (mul_le_mul h2 h3 h4 (rpow_nonneg l13_clow_pos.le _)) (mul_nonneg h5 h4)
              zero_le_one
        _ = _ := one_mul _
    · rw [indicator_of_notMem hq, mul_zero, mul_zero, abs_zero]
      exact mul_nonneg (rpow_nonneg l13_clow_pos.le _) hK0
  have hdiff : ∀ q, exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) * A.indicator (fun q => c q.1 q.2) q) -
      (G1 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) + (G2 q -
        G2 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)))) =
      A.indicator (fun q => c q.1 q.2) q * (f0 q - f2 q) := by
    intro q
    rw [hG1, hG2, hf0, hf2]; simp only
    ring
  have hJ : Integrable (fun q => G1 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) +
      (G2 q - G2 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)))) (M.pmeasI ν) :=
    hG1l.add hsubl
  have hle : ∫ q, (exp (-(M.ρ * q.1)) * (c q.1 q.2 ^ (-M.γ) *
      A.indicator (fun q => c q.1 q.2) q) - (G1 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d)) +
      (G2 q - G2 q * exp (-(M.lam (state q.2.1.2 q.1 q.2.2) * d))))) ∂(M.pmeasI ν) ≤ 0 := by
    rw [integral_sub hI0 hJ, integral_add hG1l hsubl, integral_sub hG2i hG2l]
    linarith
  have hnull : M.pmeasI ν A = 0 := by
    refine l13_null_of_integral_nonpos (hI0.sub hJ) (fun q => ?_) hle (fun q hq => ?_)
    · simp only [Pi.sub_apply]
      rw [hdiff q]
      by_cases hq : q ∈ A
      · rw [indicator_of_mem hq]
        have : f2 q < f0 q := by rw [hAdef] at hq; exact hq.2.2
        exact mul_nonneg (hO.plan.nonneg _ _) (by linarith)
      · rw [indicator_of_notMem hq, zero_mul]
    · simp only [Pi.sub_apply]
      rw [hdiff q, indicator_of_mem hq]
      have hlt : f2 q < f0 q := by rw [hAdef] at hq; exact hq.2.2
      have h := hA.dates q hq
      exact mul_pos (hO.pos ⟨h.1.le, by linarith [h.2]⟩ q.2) (by linarith)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with q hq hq1 hq2
  by_contra hlt
  push Not at hlt
  apply hq
  rw [hAdef]
  refine ⟨hq1, hq2, ?_⟩
  rw [hf0, hf2]; exact hlt


end Model

end MFG.Household
