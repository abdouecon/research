import MFGExistence.Lemma20Upper
import MFGExistence.LinkT

/-!
# Lemma 21 (stability in the rate path), in sequence form

Let `Ms n` be models with the primitives of a model `M`, all with the tail `r = r∞` after `T`,
whose cumulative returns converge to that of `M`, and let `cs n` be optimal plans of the
problem on `[0, ∞)` under `Ms n` and `c` the optimal plan under `M`, for a common law `ν` of
initial states. This file proves the parts of Lemma 21 that the existence argument uses:

* `R` and `m_r` converge uniformly on `[0, T]`;
* every subsequence of `cs` has a further subsequence along which the Cesàro means of every
  further subsequence converge almost everywhere to `c`. This replaces the weak star compactness
  of the paper's Steps 2–5 by Komlós's theorem: the limit is feasible under `M` because a change
  of the rate path costs at most `(e^ε - 1) C` of initial wealth (`st_rate_change`), its payoff is
  at least the limit of the payoffs (Fatou and the dual bound, as in Lemma 19), and the payoffs
  converge to the value under `M` by the reflected plan of Step 4 (`st_recover`); uniqueness
  (Lemma 19 (ii)) identifies the limit;
* the plans converge weakly star in `L^∞([0, T] × Ω)`, so aggregate consumption converges weakly
  on `[0, T]`, and aggregate wealth converges uniformly on `[0, T]`.

`lemma21_stability` collects these statements.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

namespace Model

/-! ## Models with the same primitives -/

section Congr

variable {M1 M2 : Model}

lemma st_popP_congr (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState) :
    M1.popP ν = M2.popP ν := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

lemma st_pmeasI_congr (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState) :
    M1.pmeasI ν = M2.pmeasI ν := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

lemma st_JI_congr (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState)
    (c : ℝ → IState × Path → ℝ) : M1.JI ν c = M2.JI ν c := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

lemma st_prun_congr (h : M1.toPrimitives = M2.toPrimitives) (c : ℝ → IState × Path → ℝ) :
    M1.prun c = M2.prun c := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

lemma st_lamW_congr (h : M1.toPrimitives = M2.toPrimitives) (ν : Measure IState) :
    M1.lamW ν = M2.lamW ν := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

lemma st_Yb_congr (h : M1.toPrimitives = M2.toPrimitives) : M1.Yb = M2.Yb := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  rfl

lemma st_Supp_congr (h : M1.toPrimitives = M2.toPrimitives) {ν : Measure IState} {A0 : ℝ}
    (hs : M1.Supp ν A0) : M2.Supp ν A0 := by
  obtain ⟨P1, r1, m1, l1, u1⟩ := M1
  obtain ⟨P2, r2, m2, l2, u2⟩ := M2
  simp only at h
  subst h
  exact hs

end Congr

/-! ## Changing the rate path -/

lemma st_abs_exp_sub_one_le {d ε : ℝ} (h : |d| ≤ ε) : |exp d - 1| ≤ exp ε - 1 := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg (by linarith [add_one_le_exp d])]
    have := exp_le_exp.mpr (le_trans (le_abs_self d) h); linarith
  · rw [abs_of_nonpos (by linarith [exp_le_one_iff.mpr hd])]
    have h1 : 2 ≤ exp d + exp (-d) := by
      have := add_one_le_exp d; have := add_one_le_exp (-d); linarith
    have h2 : exp (-d) ≤ exp ε := exp_le_exp.mpr (by rw [abs_of_nonpos hd] at h; linarith)
    linarith

/-- Two cumulative returns with the same tail differ after `T` by their difference at `T`. -/
lemma st_R_diff_le {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ht1 : M1.Tail)
    (ht2 : M2.Tail) {ε : ℝ} (hε : ∀ t ∈ Icc 0 M1.T, |M1.R t - M2.R t| ≤ ε) {s : ℝ}
    (hs : 0 ≤ s) : |M1.R s - M2.R s| ≤ ε := by
  have hT : M2.T = M1.T := by rw [← h]
  have hrinf : M2.rinf = M1.rinf := by rw [← h]
  rcases le_total s M1.T with h1 | h1
  · exact hε s ⟨hs, h1⟩
  · rw [M1.R_tail ht1 h1, M2.R_tail ht2 (by rw [hT]; exact h1), hT, hrinf]
    have := hε M1.T ⟨M1.hT.le, le_rfl⟩
    convert this using 2; ring

/-- **A change of the rate path costs little initial wealth.** If a plan keeps wealth above the
limit along a path under the rate path of `M1`, it keeps wealth above the limit under the rate
path of `M2` from the initial wealth `a₀ + (e^ε - 1)(2 Y_b + A₀ - a̲)`, where `ε` bounds
`|R₁ - R₂|` on `[0, T]`. -/
theorem st_rate_change {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ht1 : M1.Tail)
    (ht2 : M2.Tail) {ε : ℝ} (hε : ∀ t ∈ Icc 0 M1.T, |M1.R t - M2.R t| ≤ ε) {A0 : ℝ}
    {c : ℝ → IState × Path → ℝ} {p : IState × Path} (hc0 : ∀ s, 0 ≤ c s p) (hA : p.1.1 ≤ A0)
    (hI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ)
    (hw : ∀ σ, 0 ≤ σ → M1.abar ≤ M1.pw c σ p) {σ : ℝ} (hσ : 0 ≤ σ) :
    M1.abar ≤ wealth M1.y (M2.Dt 0)
      (p.1.1 + (exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar))) p.1.2 (sec c p.1) σ p.2 := by
  have hy : M2.y = M1.y := by rw [← h]
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 ⟨le_rfl, M1.hT.le⟩)
  have hE1 : Continuous fun τ => exp (-M1.R τ) := M1.continuous_R.neg.rexp
  have hE2 : Continuous fun τ => exp (-M2.R τ) := M2.continuous_R.neg.rexp
  have hD1 : ∀ τ, M1.Dt 0 τ = M1.R τ := M1.Dt0_eq
  have hD2 : ∀ τ, M2.Dt 0 τ = M2.R τ := M2.Dt0_eq
  -- the comparison of the deflators
  have hcmp : ∀ τ, 0 ≤ τ → |exp (-M2.R τ) - exp (-M1.R τ)| ≤ (exp ε - 1) * exp (-M1.R τ) := by
    intro τ hτ
    have hd := st_R_diff_le h ht1 ht2 hε hτ
    have e : exp (-M2.R τ) - exp (-M1.R τ) = exp (-M1.R τ) * (exp (M1.R τ - M2.R τ) - 1) := by
      rw [mul_sub, ← exp_add, mul_one]; congr 2; ring
    rw [e, abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (st_abs_exp_sub_one_le hd) (exp_pos _).le
  have hIσ := hI σ hσ
  have hey1 := M1.intervalIntegrable_ey p.1.2 p.2 0 σ
  have hey2 : IntervalIntegrable (fun τ => exp (-M2.R τ) * M1.y (state p.1.2 τ p.2))
      volume 0 σ := by
    have := M2.intervalIntegrable_ey p.1.2 p.2 0 σ; rwa [hy] at this
  have hec1 : IntervalIntegrable (fun τ => exp (-M1.R τ) * c τ p) volume 0 σ :=
    hIσ.continuousOn_mul hE1.continuousOn
  have hec2 : IntervalIntegrable (fun τ => exp (-M2.R τ) * c τ p) volume 0 σ :=
    hIσ.continuousOn_mul hE2.continuousOn
  -- feasibility under `M1` at prices of date zero
  have hw1 := hw σ hσ
  have hdef1 := deflated_wealth_gen M1.y (M1.Dt 0) p.1.1 p.1.2 (sec c p.1) σ p.2
  simp only [hD1] at hdef1
  have hdef2 := deflated_wealth_gen M1.y (M2.Dt 0)
    (p.1.1 + (exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar))) p.1.2 (sec c p.1) σ p.2
  simp only [hD2] at hdef2
  unfold sec at hdef1 hdef2
  simp only [Prod.mk.eta] at hdef1 hdef2
  have hpw : M1.pw c σ p = wealth M1.y (M1.Dt 0) p.1.1 p.1.2 (sec c p.1) σ p.2 := rfl
  -- the budget under `M1`
  have hbud := M1.budgetI ht1 (a := p.1.1) (j := p.1.2) (c := sec c p.1) (ω := p.2) hσ hIσ hw1
  simp only [hD1] at hbud
  unfold sec at hbud
  simp only [Prod.mk.eta] at hbud
  have hY := M1.integral_exp_neg_R_le ht1 hσ
  have hey1' : ∫ τ in (0:ℝ)..σ, exp (-M1.R τ) * M1.y (state p.1.2 τ p.2) ≤
      M1.y true * M1.KR / M1.rinf := by
    have hci : IntervalIntegrable (fun τ => exp (-M1.R τ) * M1.y true) volume 0 σ :=
      (hE1.mul continuous_const).intervalIntegrable 0 σ
    have h1 := intervalIntegral.integral_mono_on hσ hey1 hci
      (fun τ _ => mul_le_mul_of_nonneg_left (M1.y_le _) (exp_pos _).le)
    rw [intervalIntegral.integral_mul_const] at h1
    have := mul_le_mul_of_nonneg_right hY (M1.y_nonneg true)
    have e : M1.KR / M1.rinf * M1.y true = M1.y true * M1.KR / M1.rinf := by ring
    linarith
  -- the difference of the integrals
  have hdiff : |∫ τ in (0:ℝ)..σ, (exp (-M2.R τ) - exp (-M1.R τ)) *
      (M1.y (state p.1.2 τ p.2) - c τ p)| ≤
      (exp ε - 1) * (M1.y true * M1.KR / M1.rinf + ((p.1.1 - M1.abar) + M1.Yb)) := by
    have hint : IntervalIntegrable (fun τ => (exp (-M2.R τ) - exp (-M1.R τ)) *
        (M1.y (state p.1.2 τ p.2) - c τ p)) volume 0 σ := by
      have := (hey2.sub hec2).sub (hey1.sub hec1)
      refine this.congr (fun τ _ => ?_); ring
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs hσ) ?_
    have hb : IntervalIntegrable (fun τ => (exp ε - 1) * (exp (-M1.R τ) * M1.y (state p.1.2 τ p.2) +
        exp (-M1.R τ) * c τ p)) volume 0 σ := (hey1.add hec1).const_mul _
    calc ∫ τ in (0:ℝ)..σ, |(exp (-M2.R τ) - exp (-M1.R τ)) * (M1.y (state p.1.2 τ p.2) - c τ p)|
        ≤ ∫ τ in (0:ℝ)..σ, (exp ε - 1) * (exp (-M1.R τ) * M1.y (state p.1.2 τ p.2) +
            exp (-M1.R τ) * c τ p) := by
          refine intervalIntegral.integral_mono_on hσ hint.abs hb (fun τ hτ => ?_)
          rw [abs_mul]
          have hyc : |M1.y (state p.1.2 τ p.2) - c τ p| ≤ M1.y (state p.1.2 τ p.2) + c τ p := by
            rw [abs_le]; constructor <;> linarith [M1.y_nonneg (state p.1.2 τ p.2), hc0 τ]
          calc |exp (-M2.R τ) - exp (-M1.R τ)| * |M1.y (state p.1.2 τ p.2) - c τ p|
              ≤ ((exp ε - 1) * exp (-M1.R τ)) * (M1.y (state p.1.2 τ p.2) + c τ p) :=
                mul_le_mul (hcmp τ hτ.1) hyc (abs_nonneg _)
                  (mul_nonneg (by linarith [add_one_le_exp ε]) (exp_pos _).le)
            _ = _ := by ring
      _ = (exp ε - 1) * ((∫ τ in (0:ℝ)..σ, exp (-M1.R τ) * M1.y (state p.1.2 τ p.2)) +
            ∫ τ in (0:ℝ)..σ, exp (-M1.R τ) * c τ p) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hey1 hec1]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (add_le_add hey1' hbud) ?_
          linarith [add_one_le_exp ε]
  -- the limit at `σ`
  have hlim : |M1.abar * exp (-M1.R σ) - M1.abar * exp (-M2.R σ)| ≤
      (exp ε - 1) * ((-M1.abar) * M1.KR) := by
    rw [← mul_sub, abs_mul, abs_of_nonpos M1.habar, abs_sub_comm]
    have h1 := hcmp σ hσ
    have h2 : exp (-M1.R σ) ≤ M1.KR := by
      have := M1.exp_neg_R_le ht1 hσ
      have h3 : exp (-(M1.rinf * σ)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [M1.hrinf])
      have := mul_le_mul_of_nonneg_left h3 (exp_pos ((M1.rhat + M1.rinf) * M1.T)).le
      unfold KR at *; linarith
    have hpos : 0 ≤ exp ε - 1 := by linarith [add_one_le_exp ε]
    have := mul_le_mul_of_nonneg_left h2 hpos
    nlinarith [M1.habar]
  -- conclusion
  have hpos2 := exp_pos (-M2.R σ)
  have key : exp (-M2.R σ) * M1.abar ≤ exp (-M2.R σ) * wealth M1.y (M2.Dt 0)
      (p.1.1 + (exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar))) p.1.2 (sec c p.1) σ p.2 := by
    unfold sec
    rw [hdef2]
    have e2 : ∫ τ in (0:ℝ)..σ, exp (-M2.R τ) * (M1.y (state p.1.2 τ p.2) - c τ p) =
        (∫ τ in (0:ℝ)..σ, exp (-M1.R τ) * (M1.y (state p.1.2 τ p.2) - c τ p)) +
          ∫ τ in (0:ℝ)..σ, (exp (-M2.R τ) - exp (-M1.R τ)) *
            (M1.y (state p.1.2 τ p.2) - c τ p) := by
      have hA1 : IntervalIntegrable (fun τ => exp (-M1.R τ) * (M1.y (state p.1.2 τ p.2) - c τ p))
          volume 0 σ :=
        (hey1.sub hec1).congr (fun τ _ => by ring)
      have hA2 : IntervalIntegrable (fun τ => (exp (-M2.R τ) - exp (-M1.R τ)) *
          (M1.y (state p.1.2 τ p.2) - c τ p)) volume 0 σ :=
        ((hey2.sub hec2).sub (hey1.sub hec1)).congr (fun τ _ => by ring)
      rw [← intervalIntegral.integral_add hA1 hA2]
      congr 1; funext τ; ring
    rw [e2]
    have hw1' : exp (-M1.R σ) * M1.abar ≤ p.1.1 +
        ∫ τ in (0:ℝ)..σ, exp (-M1.R τ) * (M1.y (state p.1.2 τ p.2) - c τ p) := by
      rw [← hdef1]
      have := mul_le_mul_of_nonneg_left hw1 (exp_pos (-M1.R σ)).le
      rw [hpw] at this
      unfold sec at this
      simpa only [Prod.mk.eta] using this
    have hd := neg_abs_le (∫ τ in (0:ℝ)..σ, (exp (-M2.R τ) - exp (-M1.R τ)) *
      (M1.y (state p.1.2 τ p.2) - c τ p))
    have hl := neg_abs_le (M1.abar * exp (-M1.R σ) - M1.abar * exp (-M2.R σ))
    have hYb : M1.Yb = M1.y true * M1.KR / M1.rinf + (-M1.abar) * M1.KR := rfl
    have hpos : 0 ≤ exp ε - 1 := by linarith [add_one_le_exp ε]
    have hA' : (exp ε - 1) * (p.1.1 - M1.abar) ≤ (exp ε - 1) * (A0 - M1.abar) :=
      mul_le_mul_of_nonneg_left (by linarith) hpos
    nlinarith
  exact le_of_mul_le_mul_left key hpos2

/-! ## Komlós's theorem, feasibility and payoff of the limit -/

section Limit

variable (M : Model)

/-- **Komlós step for plans feasible under different rate paths.** If `cs n` is feasible under
`Ms n`, which has the primitives of `M`, a subsequence has a limit plan `cbar` such that the Cesàro
means along every further subsequence converge to `cbar` almost everywhere. -/
theorem st_komlos {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {Ms : ℕ → Model} (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives)
    (htails : ∀ n, (Ms n).Tail) {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ n, IsPPlan (cs n))
    (hf : ∀ n, (Ms n).PFeasI ν (cs n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ cbar : ℝ → IState × Path → ℝ, IsPPlan cbar ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ᵐ q ∂(M.pmeasI ν),
        Tendsto (fun N => cesaro (fun n => cs (φ (ψ n))) N q.1 q.2) atTop (𝓝 (cbar q.1 q.2)) := by
  have hL : ∀ n, Integrable (fun q : ℝ × (IState × Path) => cs n q.1 q.2) (M.lamW ν) ∧
      ∫ q, |cs n q.1 q.2| ∂(M.lamW ν) ≤ (A0 - M.abar) + M.Yb := by
    intro n
    have h := (Ms n).integrable_lamW (htails n) (st_Supp_congr (hprim n).symm hsupp) (hc n) (hf n)
    have habar : (Ms n).abar = M.abar := by rw [hprim n]
    rw [st_lamW_congr (hprim n), st_Yb_congr (hprim n), habar] at h
    exact h
  obtain ⟨φ, g, hφ, -, hconv⟩ := komlos (M.lamW ν) (fun n q => cs n q.1 q.2)
    (fun n => (hL n).1) ⟨(A0 - M.abar) + M.Yb, fun n => (hL n).2⟩
  have hcp : ∀ N, IsPPlan (cesaro (fun n => cs (φ n)) N) :=
    fun N => isPPlan_cesaro (fun n => hc (φ n)) N
  refine ⟨φ, hφ, fun σ p => max 0 (limsup (fun N => cesaro (fun n => cs (φ n)) N σ p) atTop),
    ⟨?_, fun σ p => le_max_left _ _, fun σ hσ x ω ω' hn hn' hs => ?_⟩, ?_⟩
  · exact measurable_const.max (Measurable.limsup fun N => (hcp N).meas)
  · show max 0 (limsup _ atTop) = max 0 (limsup _ atTop)
    congr 2; funext N; exact (hcp N).adapted σ hσ x ω ω' hn hn' hs
  · intro ψ hψ
    have h0 : ∀ᵐ q ∂(M.lamW ν), Tendsto (fun N => cesaro (fun n => cs (φ n)) N q.1 q.2) atTop
        (𝓝 (g q)) := hconv id strictMono_id
    have hψ' : ∀ᵐ q ∂(M.lamW ν), Tendsto (fun N => cesaro (fun n => cs (φ (ψ n))) N q.1 q.2)
        atTop (𝓝 (g q)) := hconv ψ hψ
    filter_upwards [(M.pmeasI_ac_lamW ν).ae_le h0, (M.pmeasI_ac_lamW ν).ae_le hψ'] with q hq hq'
    have hlim : limsup (fun N => cesaro (fun n => cs (φ n)) N q.1 q.2) atTop = g q :=
      hq.limsup_eq
    have hg0 : 0 ≤ g q := ge_of_tendsto' hq fun N => (hcp N).nonneg _ _
    change Tendsto _ atTop (𝓝 (max 0 (limsup _ atTop)))
    rw [hlim, max_eq_right hg0]; exact hq'

/-- **The limit of nearly feasible plans is feasible**: if the wealth of plans at each date falls
below the limit by at most `e^{R(σ)} δ_N` with `δ_N → 0`, an almost everywhere limit keeps wealth
above the limit (Fatou's lemma along each path, as in `pfeasI_limit`). -/
theorem st_pfeasI_limit {ν : Measure IState} [IsProbabilityMeasure ν]
    {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ N, IsPPlan (cs N)) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hf : ∀ᵐ p ∂(M.popP ν), ∀ N σ, 0 ≤ σ → IntervalIntegrable (fun s => cs N s p) volume 0 σ ∧
      M.abar - exp (M.R σ) * δ N ≤ M.pw (cs N) σ p)
    {cbar : ℝ → IState × Path → ℝ} (hcb : IsPPlan cbar)
    (hconv : ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cs N q.1 q.2) atTop (𝓝 (cbar q.1 q.2))) :
    M.PFeasI ν cbar := by
  have hp := ae_ae_swap hconv
  filter_upwards [hp, hf] with p hpc hfp
  intro σ hσ
  have hE : Continuous fun τ => exp (-M.Dt 0 τ) := (M.continuous_Dt 0).neg.rexp
  have hEy := M.intervalIntegrable_ey_t 0 p.1.2 p.2 0 σ
  set Y := ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * M.y (state p.1.2 τ p.2) with hY
  set B := p.1.1 + Y - exp (-M.Dt 0 σ) * M.abar with hB
  -- the bound on deflated consumption of each plan
  have hbound : ∀ N, ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cs N τ p ≤ B + δ N := by
    intro N
    obtain ⟨hI, hw⟩ := hfp N σ hσ
    have h := deflated_wealth_gen M.y (M.Dt 0) p.1.1 p.1.2 (sec (cs N) p.1) σ p.2
    have hEc : IntervalIntegrable (fun τ => exp (-M.Dt 0 τ) * cs N τ p) volume 0 σ :=
      hI.continuousOn_mul hE.continuousOn
    have hsplit : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) *
        (M.y (state p.1.2 τ p.2) - sec (cs N) p.1 τ p.2) =
        Y - ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cs N τ p := by
      rw [hY, ← intervalIntegral.integral_sub hEy hEc]; congr 1; funext τ; unfold sec; ring
    rw [hsplit] at h
    have := mul_le_mul_of_nonneg_left hw (exp_pos (-M.Dt 0 σ)).le
    have hDR : exp (-M.Dt 0 σ) * exp (M.R σ) = 1 := by
      rw [← exp_add, M.Dt0_eq]; simp
    have e1 : exp (-M.Dt 0 σ) * (M.abar - exp (M.R σ) * δ N) =
        exp (-M.Dt 0 σ) * M.abar - (exp (-M.Dt 0 σ) * exp (M.R σ)) * δ N := by ring
    rw [e1, hDR, one_mul] at this
    unfold pw at this
    rw [hB]; linarith
  -- Fatou on `(0, σ]`
  have hmN : ∀ N, Measurable fun τ => ENNReal.ofReal (exp (-M.Dt 0 τ) * cs N τ p) := fun N =>
    (hE.measurable.mul ((hc N).meas.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal
  have hconvσ : ∀ᵐ τ ∂(volume.restrict (Ioc 0 σ)), Tendsto (fun N => cs N τ p) atTop
      (𝓝 (cbar τ p)) :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => (le_of_lt hx.1 : (0:ℝ) ≤ x)) hpc
  have hlimf : ∀ᵐ τ ∂(volume.restrict (Ioc 0 σ)),
      liminf (fun N => ENNReal.ofReal (exp (-M.Dt 0 τ) * cs N τ p)) atTop =
        ENNReal.ofReal (exp (-M.Dt 0 τ) * cbar τ p) := by
    filter_upwards [hconvσ] with τ hτ
    exact ((ENNReal.continuous_ofReal.tendsto _).comp (hτ.const_mul _)).liminf_eq
  have hfat := lintegral_liminf_le (u := atTop) (μ := volume.restrict (Ioc 0 σ)) hmN
  rw [lintegral_congr_ae hlimf] at hfat
  have hlimB : Tendsto (fun N => ENNReal.ofReal (B + δ N)) atTop (𝓝 (ENNReal.ofReal B)) := by
    have h0 := (ENNReal.continuous_ofReal.tendsto (B + 0)).comp (hδ.const_add B)
    rw [add_zero] at h0
    exact h0
  have hle : ∫⁻ τ in Ioc 0 σ, ENNReal.ofReal (exp (-M.Dt 0 τ) * cbar τ p) ≤ ENNReal.ofReal B := by
    refine le_trans hfat ?_
    rw [← hlimB.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun N => ?_)
    obtain ⟨hI, -⟩ := hfp N σ hσ
    have hI' : IntegrableOn (fun τ => exp (-M.Dt 0 τ) * cs N τ p) (Ioc 0 σ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mp (hI.continuousOn_mul hE.continuousOn)
    change ∫⁻ τ in Ioc 0 σ, ENNReal.ofReal (exp (-M.Dt 0 τ) * cs N τ p) ≤
      ENNReal.ofReal (B + δ N)
    rw [← ofReal_integral_eq_lintegral_ofReal hI'
      (ae_of_all _ fun τ => mul_nonneg (exp_pos _).le ((hc N).nonneg τ p)),
      ← intervalIntegral.integral_of_le hσ]
    exact ENNReal.ofReal_le_ofReal (hbound N)
  -- integrability of the limit and the bound on its deflated consumption
  have hmb : Measurable fun τ => exp (-M.Dt 0 τ) * cbar τ p :=
    hE.measurable.mul (hcb.meas.comp (measurable_id.prodMk measurable_const))
  have hIb : IntegrableOn (fun τ => exp (-M.Dt 0 τ) * cbar τ p) (Ioc 0 σ) := by
    refine ⟨hmb.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have e : ∀ τ, ‖exp (-M.Dt 0 τ) * cbar τ p‖ₑ = ENNReal.ofReal (exp (-M.Dt 0 τ) * cbar τ p) :=
      fun τ => Real.eNorm_eq_ofReal (mul_nonneg (exp_pos _).le (hcb.nonneg τ p))
    simp only [e]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hIbI : IntervalIntegrable (fun τ => exp (-M.Dt 0 τ) * cbar τ p) volume 0 σ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hσ).mpr hIb
  have hintle : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cbar τ p ≤ B := by
    rw [intervalIntegral.integral_of_le hσ, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun τ => mul_nonneg (exp_pos _).le (hcb.nonneg τ p)) hmb.aestronglyMeasurable]
    have hB0 : 0 ≤ B := by
      have h1 : ∀ N, -δ N ≤ B := fun N => by
        have := le_trans (intervalIntegral.integral_nonneg hσ fun τ _ =>
          mul_nonneg (exp_pos _).le ((hc N).nonneg τ p)) (hbound N)
        linarith
      have h2 : Tendsto (fun N => -δ N) atTop (𝓝 0) := by simpa using hδ.neg
      exact le_of_tendsto' h2 h1
    exact ENNReal.toReal_le_of_le_ofReal hB0 hle
  refine ⟨?_, ?_⟩
  · have hD : Continuous fun τ => exp (M.Dt 0 τ) := (M.continuous_Dt 0).rexp
    have := hIbI.continuousOn_mul hD.continuousOn
    refine this.congr ?_
    intro τ _
    simp only
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  · have h := deflated_wealth_gen M.y (M.Dt 0) p.1.1 p.1.2 (sec cbar p.1) σ p.2
    have hsplit : ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) *
        (M.y (state p.1.2 τ p.2) - sec cbar p.1 τ p.2) =
        Y - ∫ τ in (0:ℝ)..σ, exp (-M.Dt 0 τ) * cbar τ p := by
      rw [hY, ← intervalIntegral.integral_sub hEy hIbI]; congr 1; funext τ; unfold sec; ring
    rw [hsplit] at h
    unfold pw
    have hpos := exp_pos (-M.Dt 0 σ)
    have key : exp (-M.Dt 0 σ) * M.abar ≤
        exp (-M.Dt 0 σ) * wealth M.y (M.Dt 0) p.1.1 p.1.2 (sec cbar p.1) σ p.2 := by
      rw [h, hB] at *; linarith
    exact le_of_mul_le_mul_left key hpos


set_option maxHeartbeats 2000000 in
-- Fatou's lemma along each path and the dual bound elaborate slowly
/-- **Upper semicontinuity of the payoff** (Lemma 19's `JI_limit`), for plans that need not be
feasible under `M` but whose discounted consumption has the bound of feasible plans. -/
theorem st_JI_limit (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ N, IsPPlan (cs N))
    (hdisc : ∀ N, Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) * cs N q.1 q.2)
      (M.pmeasI ν) ∧ ∫ q, exp (-(M.ρ * q.1)) * cs N q.1 q.2 ∂(M.pmeasI ν) ≤
        exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb))
    (hb : ∀ N, M.JI ν (cs N) ≠ ⊥) {S : ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hS : ∀ N, S - δ N ≤ (M.JI ν (cs N)).toReal)
    {cbar : ℝ → IState × Path → ℝ} (hcb : IsPPlan cbar) (hfb : M.PFeasI ν cbar)
    (hconv : ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cs N q.1 q.2) atTop (𝓝 (cbar q.1 q.2))) :
    M.JI ν cbar ≠ ⊥ ∧ S ≤ (M.JI ν cbar).toReal := by
  set C1 := exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) with hC1
  have hd : ∀ N, M.PPos (M.pmeasI ν) (cs N) ∧ Integrable (M.prun (cs N)) (M.pmeasI ν) :=
    fun N => M.JI_ne_bot (hb N)
  have hposall : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → ∀ N, 0 < cs N q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · have : ∀ᵐ q ∂(M.pmeasI ν), ∀ N, 0 < cs N q.1 q.2 := ae_all_iff.mpr fun N => (hd N).1 hγ
      filter_upwards [this] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  have hq0 : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ q.1 := by
    rw [ae_iff]
    have e : {q : ℝ × (IState × Path) | ¬0 ≤ q.1} = {σ : ℝ | ¬0 ≤ σ} ×ˢ univ := by
      ext q; simp
    rw [e, pmeasI, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ici]
    have : {σ : ℝ | ¬0 ≤ σ} ∩ Ici 0 = ∅ := by ext σ; simp
    rw [this, measure_empty, zero_mul]
  -- the estimate for a fixed dual parameter `λ`
  have key : ∀ lam : ℝ, 0 < lam →
      M.JI ν cbar ≠ ⊥ ∧ S - lam * C1 ≤ (M.JI ν cbar).toReal := by
    intro lam hlam
    set H := hstar M.γ lam with hH
    set K := H / M.ρ + lam * C1 - S with hK
    -- the nonnegative integrands
    obtain ⟨hN, hNdef⟩ : ∃ hN : ℕ → ℝ × (IState × Path) → ℝ, hN = fun N q =>
        exp (-(M.ρ * q.1)) * (H + lam * cs N q.1 q.2 - util M.γ (cs N q.1 q.2)) := ⟨_, rfl⟩
    obtain ⟨hL, hLdef⟩ : ∃ hL : ℝ × (IState × Path) → ℝ, hL = fun q =>
        exp (-(M.ρ * q.1)) * (H + lam * cbar q.1 q.2 - util M.γ (cbar q.1 q.2)) := ⟨_, rfl⟩
    have hNsplit : ∀ N q, hN N q = H * exp (-(M.ρ * q.1)) +
        lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2) - M.prun (cs N) q := by
      intro N q; rw [hNdef]; unfold prun; ring
    have hLsplit : ∀ q, M.prun cbar q = H * exp (-(M.ρ * q.1)) +
        lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2) - hL q := by
      intro q; rw [hLdef]; unfold prun; ring
    have hNint : ∀ N, Integrable (hN N) (M.pmeasI ν) := by
      intro N
      have e : hN N = fun q => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2) - M.prun (cs N) q := funext (hNsplit N)
      rw [e]
      exact ((M.integrable_exp_pmeasI.const_mul H).add
        ((hdisc N).1.const_mul lam)).sub (hd N).2
    have hN0 : ∀ N, ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ hN N q := by
      intro N
      filter_upwards [hposall] with q hq
      rw [hNdef]
      have := util_sub_le_hstar M.hγ hlam ((hc N).nonneg q.1 q.2) (fun h => hq h N)
      exact mul_nonneg (exp_pos _).le (by rw [hH]; linarith)
    have hNval : ∀ N, ∫ q, hN N q ∂(M.pmeasI ν) ≤ K + δ N := by
      intro N
      have hA1 : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)))
          (M.pmeasI ν) := M.integrable_exp_pmeasI.const_mul H
      have hA2 : Integrable (fun q : ℝ × (IState × Path) =>
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2)) (M.pmeasI ν) :=
        (hdisc N).1.const_mul lam
      have hA : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2)) (M.pmeasI ν) := hA1.add hA2
      rw [integral_congr_ae (ae_of_all _ fun q => hNsplit N q), integral_sub hA (hd N).2,
        integral_add hA1 hA2, integral_const_mul, integral_const_mul, M.integral_exp_pmeasI]
      have h1 := (hdisc N).2
      have h2 := hS N
      rw [M.JI_eq (hd N).1 (hd N).2, EReal.toReal_coe] at h2
      have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
      rw [hK]
      have : H * (1 / M.ρ) = H / M.ρ := by ring
      linarith
    have hK0 : 0 ≤ K := by
      have h1 : ∀ N, -δ N ≤ K := fun N => by
        have := integral_nonneg_of_ae (hN0 N); linarith [hNval N]
      have h2 : Tendsto (fun N => -δ N) atTop (𝓝 0) := by simpa using hδ.neg
      exact le_of_tendsto' h2 h1
    -- Fatou
    have hGm : ∀ N, Measurable fun q => ENNReal.ofReal (hN N q) := by
      intro N
      have e : hN N = fun q => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cs N q.1 q.2) - M.prun (cs N) q := funext (hNsplit N)
      rw [e]
      exact (((measurable_fst.const_mul M.ρ).neg.exp.const_mul H).add
        (((measurable_fst.const_mul M.ρ).neg.exp.mul (hc N).meas).const_mul lam)).sub
          (M.measurable_prun (hc N).meas) |>.ennreal_ofReal
    have hfat := lintegral_liminf_le (u := atTop) (μ := M.pmeasI ν) hGm
    have hrhs : liminf (fun N => ∫⁻ q, ENNReal.ofReal (hN N q) ∂(M.pmeasI ν)) atTop ≤
        ENNReal.ofReal K := by
      have e : ∀ N, ∫⁻ q, ENNReal.ofReal (hN N q) ∂(M.pmeasI ν) =
          ENNReal.ofReal (∫ q, hN N q ∂(M.pmeasI ν)) := fun N =>
        (ofReal_integral_eq_lintegral_ofReal (hNint N) (hN0 N)).symm
      simp only [e]
      have hlim : Tendsto (fun N => ENNReal.ofReal (K + δ N)) atTop (𝓝 (ENNReal.ofReal K)) := by
        have h0 := (ENNReal.continuous_ofReal.tendsto (K + 0)).comp (hδ.const_add K)
        rw [add_zero] at h0
        exact h0
      calc liminf (fun N => ENNReal.ofReal (∫ q, hN N q ∂(M.pmeasI ν))) atTop
          ≤ liminf (fun N => ENNReal.ofReal (K + δ N)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun N => ENNReal.ofReal_le_ofReal (hNval N))
        _ = ENNReal.ofReal K := hlim.liminf_eq
    -- the pointwise limit
    have hpt : ∀ᵐ q ∂(M.pmeasI ν),
        liminf (fun N => ENNReal.ofReal (hN N q)) atTop =
          if 1 ≤ M.γ ∧ cbar q.1 q.2 = 0 then ⊤ else ENNReal.ofReal (hL q) := by
      filter_upwards [hconv, hposall] with q hq hpq
      split_ifs with hcase
      · -- `u(c) → -∞`
        obtain ⟨hγ, hz⟩ := hcase
        have hw : Tendsto (fun N => cs N q.1 q.2) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hz ▸ hq, Eventually.of_forall fun N => hpq hγ N⟩
        have hu := (tendsto_util_atBot hγ).comp hw
        have h1 : Tendsto (fun N => H + lam * cs N q.1 q.2 - util M.γ (cs N q.1 q.2)) atTop
            atTop := by
          have h2 : Tendsto (fun N => H + lam * cs N q.1 q.2) atTop (𝓝 (H + lam * 0)) := by
            rw [← hz]; exact (hq.const_mul lam).const_add H
          have h3 : Tendsto (fun N => -util M.γ (cs N q.1 q.2)) atTop atTop :=
            tendsto_neg_atBot_atTop.comp hu
          simpa [sub_eq_add_neg] using h2.add_atTop h3
        have h4 : Tendsto (fun N => hN N q) atTop atTop := by
          rw [hNdef]; exact h1.const_mul_atTop (exp_pos _)
        exact ((ENNReal.tendsto_ofReal_atTop).comp h4).liminf_eq
      · have hc' : ContinuousAt (util M.γ) (cbar q.1 q.2) := by
          by_cases hγ : 1 ≤ M.γ
          · have hpos : 0 < cbar q.1 q.2 := lt_of_le_of_ne (hcb.nonneg _ _)
              (fun h => hcase ⟨hγ, h.symm⟩)
            exact util_continuousAt hpos
          · push Not at hγ
            exact (util_continuous_of_lt_one hγ).continuousAt
        have h1 : Tendsto (fun N => hN N q) atTop (𝓝 (hL q)) := by
          rw [hNdef, hLdef]
          exact (((hq.const_mul lam).const_add H).sub (hc'.tendsto.comp hq)).const_mul _
        exact ((ENNReal.continuous_ofReal.tendsto _).comp h1).liminf_eq
    -- positivity of the limit plan
    have hmL : Measurable fun q => liminf (fun N => ENNReal.ofReal (hN N q)) atTop :=
      Measurable.liminf hGm
    have hlt : ∫⁻ q, liminf (fun N => ENNReal.ofReal (hN N q)) atTop ∂(M.pmeasI ν) < ⊤ :=
      lt_of_le_of_lt (le_trans hfat hrhs) ENNReal.ofReal_lt_top
    have hposb : M.PPos (M.pmeasI ν) cbar := by
      intro hγ
      have hZ : (M.pmeasI ν) {q | cbar q.1 q.2 = 0} = 0 := by
        by_contra hZ
        have htop : ∫⁻ q, liminf (fun N => ENNReal.ofReal (hN N q)) atTop ∂(M.pmeasI ν) = ⊤ := by
          refine lintegral_eq_top_of_measure_eq_top_ne_zero hmL.aemeasurable ?_
          intro h0
          apply hZ
          refine measure_mono_null_ae ?_ h0
          filter_upwards [hpt] with q hq hz
          show liminf (fun N => ENNReal.ofReal (hN N q)) atTop = ⊤
          rw [hq, ite_eq_left ⟨hγ, hz⟩]
        exact absurd htop (ne_of_lt hlt)
      have : ∀ᵐ q ∂(M.pmeasI ν), cbar q.1 q.2 ≠ 0 := by
        rw [ae_iff]; simpa using hZ
      filter_upwards [this] with q hq
      exact lt_of_le_of_ne (hcb.nonneg _ _) (Ne.symm hq)
    -- the integrable bound
    have hpt' : ∀ᵐ q ∂(M.pmeasI ν),
        liminf (fun N => ENNReal.ofReal (hN N q)) atTop = ENNReal.ofReal (hL q) := by
      have hpos' : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < cbar q.1 q.2 := by
        by_cases hγ : 1 ≤ M.γ
        · filter_upwards [hposb hγ] with q hq using fun _ => hq
        · exact ae_of_all _ fun q h => absurd h hγ
      filter_upwards [hpt, hpos'] with q hq hp
      rw [hq]
      split_ifs with hcase
      · exact absurd hcase.2 (ne_of_gt (hp hcase.1))
      · rfl
    have hL0 : ∀ᵐ q ∂(M.pmeasI ν), 0 ≤ hL q := by
      have hpos' : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → 0 < cbar q.1 q.2 := by
        by_cases hγ : 1 ≤ M.γ
        · filter_upwards [hposb hγ] with q hq using fun _ => hq
        · exact ae_of_all _ fun q h => absurd h hγ
      filter_upwards [hpos'] with q hq
      rw [hLdef]
      have := util_sub_le_hstar M.hγ hlam (hcb.nonneg q.1 q.2) hq
      exact mul_nonneg (exp_pos _).le (by rw [hH]; linarith)
    have hLm : Measurable hL := by
      rw [hLdef]
      exact (measurable_fst.const_mul M.ρ).neg.exp.mul ((measurable_const.add
        (hcb.meas.const_mul lam)).sub ((measurable_util M.γ).comp hcb.meas))
    have hLlin : ∫⁻ q, ENNReal.ofReal (hL q) ∂(M.pmeasI ν) ≤ ENNReal.ofReal K := by
      rw [← lintegral_congr_ae hpt']; exact le_trans hfat hrhs
    have hLint : Integrable hL (M.pmeasI ν) := by
      refine ⟨hLm.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have e : ∫⁻ q, ‖hL q‖ₑ ∂(M.pmeasI ν) = ∫⁻ q, ENNReal.ofReal (hL q) ∂(M.pmeasI ν) :=
        lintegral_congr_ae (hL0.mono fun q hq => Real.eNorm_eq_ofReal hq)
      rw [e]; exact lt_of_le_of_lt hLlin ENNReal.ofReal_lt_top
    have hLle : ∫ q, hL q ∂(M.pmeasI ν) ≤ K := by
      rw [integral_eq_lintegral_of_nonneg_ae hL0 hLm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hK0 hLlin
    -- the payoff of the limit plan
    obtain ⟨hcbI, hcbB⟩ := M.discCons htail hsupp hcb hfb
    have hrunI : Integrable (M.prun cbar) (M.pmeasI ν) := by
      have e : M.prun cbar = fun q => H * exp (-(M.ρ * q.1)) +
          lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2) - hL q := funext hLsplit
      rw [e]
      exact ((M.integrable_exp_pmeasI.const_mul H).add (hcbI.const_mul lam)).sub hLint
    rw [M.JI_eq hposb hrunI, EReal.toReal_coe]
    refine ⟨EReal.coe_ne_bot _, ?_⟩
    have hB1 : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)))
        (M.pmeasI ν) := M.integrable_exp_pmeasI.const_mul H
    have hB2 : Integrable (fun q : ℝ × (IState × Path) =>
        lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2)) (M.pmeasI ν) := hcbI.const_mul lam
    have hB : Integrable (fun q : ℝ × (IState × Path) => H * exp (-(M.ρ * q.1)) +
        lam * (exp (-(M.ρ * q.1)) * cbar q.1 q.2)) (M.pmeasI ν) := hB1.add hB2
    rw [integral_congr_ae (ae_of_all _ fun q => hLsplit q), integral_sub hB hLint,
      integral_add hB1 hB2, integral_const_mul, integral_const_mul, M.integral_exp_pmeasI]
    have h1 : 0 ≤ ∫ q, exp (-(M.ρ * q.1)) * cbar q.1 q.2 ∂(M.pmeasI ν) :=
      integral_nonneg fun q => mul_nonneg (exp_pos _).le (hcb.nonneg _ _)
    have h2 := mul_nonneg hlam.le h1
    rw [hK] at hLle
    have : H * (1 / M.ρ) = H / M.ρ := by ring
    linarith
  -- letting `λ → 0`
  have hb1 : M.JI ν cbar ≠ ⊥ := (key 1 one_pos).1
  refine ⟨hb1, le_of_forall_pos_lt_add fun ε hε => ?_⟩
  have hl : 0 < ε / (|C1| + 1) := by positivity
  have h := (key _ hl).2
  have h3 : ε / (|C1| + 1) * C1 < ε := by
    have h4 : ε / (|C1| + 1) * C1 ≤ ε / (|C1| + 1) * |C1| :=
      mul_le_mul_of_nonneg_left (le_abs_self C1) hl.le
    have h5 : ε / (|C1| + 1) * |C1| < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C1]
    linarith
  linarith


end Limit

/-! ## Step 4: the reflected plan under the new rate path -/

section Reflect

variable (M : Model)

/-- **The reflected plan of Step 4 of Lemma 21.** Along each path, follow `c`, except that, when
wealth under the rate path `rr` sits at the limit, consume `min(c, y + r̃ a̲)`. -/
noncomputable def stRefl (rr : ℝ → ℝ) (c : ℝ → IState × Path → ℝ) (σ : ℝ) (p : IState × Path) :
    ℝ :=
  reflPlan M.y rr M.abar p.1.2 p.1.1 (sec c p.1) σ p.2

variable {M}

lemma st_measurable_refl {rr : ℝ → ℝ} (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    {c : ℝ → IState × Path → ℝ} (hc : Measurable (Function.uncurry c)) :
    Measurable (Function.uncurry (M.stRefl rr c)) := by
  have hD : Continuous (Dg rr) := by
    unfold Dg; exact intervalIntegral.continuous_primitive (intervalIntegrable_of_bdd hm hb) 0
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd
      (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  have hdisp : Measurable fun q : ℝ × (IState × Path) =>
      M.y (state q.2.1.2 q.1 q.2.2) + rr q.1 * M.abar :=
    ((measurable_from_top (f := M.y)).comp hst).add ((hm.comp measurable_fst).mul_const _)
  have hphi : Measurable (Function.uncurry fun (τ : ℝ) (p : IState × Path) =>
      exp (-Dg rr τ) * (c τ p - (M.y (state p.1.2 τ p.2) + rr τ * M.abar))) :=
    (hD.measurable.comp measurable_fst).neg.exp.mul (hc.sub hdisp)
  have hGR : Measurable fun x : ℝ × (IState × Path) =>
      GR M.y rr M.abar x.2.1.2 x.2.1.1 (sec c x.2.1) x.1 x.2.2 := by
    unfold GR Skorokhod.prim phiR dispInc sec
    exact (measurable_const.sub measurable_snd.fst.fst).add
      (measurable_intervalIntegral_param' hphi)
  have hellR : Measurable fun x : ℝ × (IState × Path) =>
      ellR M.y rr M.abar x.2.1.2 x.2.1.1 (sec c x.2.1) x.1 x.2.2 := by
    unfold ellR
    refine Measurable.iSup fun q => Measurable.ite ?_ ?_ measurable_const
    · exact (MeasurableSet.const (0 ≤ (q : ℝ))).inter
        (measurableSet_le (measurable_const (a := (q : ℝ))) measurable_fst)
    · exact (hGR.comp ((measurable_const (a := (q : ℝ))).prodMk measurable_snd)).max
        measurable_const
  have hdisp' : Measurable fun x : ℝ × (IState × Path) =>
      dispInc M.y rr M.abar x.2.1.2 x.1 x.2.2 := by
    unfold dispInc; exact hdisp
  have hc' : Measurable fun x : ℝ × (IState × Path) => sec c x.2.1 x.1 x.2.2 := by
    unfold sec; exact hc
  change Measurable fun x : ℝ × (IState × Path) =>
    reflPlan M.y rr M.abar x.2.1.2 x.2.1.1 (sec c x.2.1) x.1 x.2.2
  unfold reflPlan
  exact hc'.sub (Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_eq_fun hellR hGR)) ((hc'.sub hdisp').max measurable_const) measurable_const)

lemma st_isPPlan_refl {rr : ℝ → ℝ} (hm : Measurable rr) {B : ℝ} (hb : ∀ s, |rr s| ≤ B)
    (hpos : ∀ s i, 0 ≤ M.y i + rr s * M.abar) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) :
    IsPPlan (M.stRefl rr c) where
  meas := st_measurable_refl hm hb hc.meas
  nonneg := fun σ p =>
    (isPlan_reflPlan (j := p.1.2) (a := p.1.1) hm hb hpos (hc.isPlan_sec p.1)).nonneg σ p.2
  adapted := fun σ hσ x ω ω' hn hn' hs =>
    (isPlan_reflPlan (j := x.2) (a := x.1) hm hb hpos (hc.isPlan_sec x)).adapted σ hσ ω ω' hn
      hn' hs

/-- The reflected plan consumes at least `min(c, z̲)`. -/
lemma st_refl_ge {rr : ℝ → ℝ} (hrr : ∀ s, rr s ≤ M.rhi) (c : ℝ → IState × Path → ℝ) (σ : ℝ)
    (p : IState × Path) : min (c σ p) M.zlo ≤ M.stRefl rr c σ p := by
  unfold stRefl reflPlan sec
  simp only [Prod.mk.eta]
  have hd := M.dispInc_ge (state p.1.2 σ p.2) (hrr σ)
  split_ifs
  · rcases le_total (c σ p - dispInc M.y rr M.abar p.1.2 σ p.2) 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]
      unfold dispInc at h ⊢
      exact le_trans (min_le_right _ _) (by linarith)
  · simp

lemma st_refl_le {rr : ℝ → ℝ} (c : ℝ → IState × Path → ℝ) (σ : ℝ) (p : IState × Path) :
    M.stRefl rr c σ p ≤ c σ p := by
  unfold stRefl reflPlan sec
  simp only [Prod.mk.eta]
  split_ifs
  · linarith [le_max_right (c σ p - dispInc M.y rr M.abar p.1.2 σ p.2) 0]
  · simp

set_option maxHeartbeats 1000000 in
-- the feasibility and payoff estimates for the reflected plan elaborate slowly
/-- **Step 4 of Lemma 21: the recovery plan.** If `c` keeps wealth above the limit under `M1` and
has a finite payoff, its reflected plan under the rate path of `M2` keeps wealth above the limit
under `M2`, and its payoff is at most `z̲^{-γ} e^{r̂T} η` below that of `c`, where
`η = (e^ε - 1)(2 Y_b + A₀ - a̲)` and `ε` bounds `|R₁ - R₂|` on `[0, T]`. -/
theorem st_recover {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ht1 : M1.Tail)
    (ht2 : M2.Tail) {ε : ℝ} (hε : ∀ t ∈ Icc 0 M1.T, |M1.R t - M2.R t| ≤ ε)
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M1.Supp ν A0)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M1.PFeasI ν c) (hJ : M1.JI ν c ≠ ⊥) :
    IsPPlan (M1.stRefl M2.r c) ∧ M2.PFeasI ν (M1.stRefl M2.r c) ∧
      M1.JI ν (M1.stRefl M2.r c) ≠ ⊥ ∧
      (M1.JI ν c).toReal - M1.zlo ^ (-M1.γ) * (exp (M1.rhat * M1.T) *
        ((exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar)))) ≤ (M1.JI ν (M1.stRefl M2.r c)).toReal := by
  have hy : M2.y = M1.y := by rw [← h]
  have habar : M2.abar = M1.abar := by rw [← h]
  have hrhi : M2.rhi = M1.rhi := by rw [← h]
  have hrhat : M2.rhat = M1.rhat := by rw [← h]
  have hT : M2.T = M1.T := by rw [← h]
  have hρ : M2.ρ = M1.ρ := by rw [← h]
  have hm : Measurable M2.r := M2.hr_meas
  have hb : ∀ s, |M2.r s| ≤ M2.rhat := M2.abs_r_le
  have hpos : ∀ s i, 0 ≤ M1.y i + M2.r s * M1.abar := fun s i => by
    have := (M2.dispInc_pos i (M2.hr_hi s)).le; rwa [hy, habar] at this
  have hrr : ∀ s, M2.r s ≤ M1.rhi := fun s => hrhi ▸ M2.hr_hi s
  have hP := st_isPPlan_refl (M := M1) hm hb hpos hc
  obtain ⟨c', hc'⟩ : ∃ c', c' = M1.stRefl M2.r c := ⟨_, rfl⟩
  rw [← hc'] at hP ⊢
  have hA0 : M1.abar ≤ A0 := by
    obtain ⟨x, hx⟩ := (hsupp : ∀ᵐ x ∂ν, M1.abar ≤ x.1 ∧ x.1 ≤ A0).exists
    exact le_trans hx.1 hx.2
  obtain ⟨η, hη⟩ : ∃ η, η = (exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar)) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by
    rw [hη]
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 ⟨le_rfl, M1.hT.le⟩)
    exact mul_nonneg (by linarith [add_one_le_exp ε, one_le_exp hε0])
      (by linarith [M1.Yb_nonneg])
  have hDg : M2.Dt 0 = Dg M2.r := funext fun σ => by rw [M2.Dt0_eq]; rfl
  have hsec : ∀ x : IState, sec c' x = reflPlan M1.y M2.r M1.abar x.2 x.1 (sec c x) := by
    intro x; rw [hc']; rfl
  have hle : ∀ σ p, c' σ p ≤ c σ p := fun σ p => by rw [hc']; exact st_refl_le c σ p
  have hge : ∀ σ p, min (c σ p) M1.zlo ≤ c' σ p := fun σ p => by
    rw [hc']; exact st_refl_ge hrr c σ p
  -- along a good path
  have hpath : ∀ᵐ p ∂(M1.popP ν), (∀ σ, 0 ≤ σ →
      IntervalIntegrable (fun s => c' s p) volume 0 σ ∧ M2.abar ≤ M2.pw c' σ p) ∧
      IntegrableOn (fun σ => exp (-(M1.ρ * σ)) * (c σ p - c' σ p)) (Ici 0) ∧
      ∫ σ in Ici 0, exp (-(M1.ρ * σ)) * (c σ p - c' σ p) ≤ exp (M1.rhat * M1.T) * η := by
    filter_upwards [hf, M1.ae_popP_of_ae hsupp] with p hp hA
    have hcI : ∀ σ, 0 ≤ σ → IntervalIntegrable (fun τ => sec c p.1 τ p.2) volume 0 σ :=
      fun σ hσ => (hp σ hσ).1
    have hfe : ∀ σ, 0 ≤ σ →
        M1.abar ≤ wealth M1.y (Dg M2.r) (p.1.1 + η) p.1.2 (sec c p.1) σ p.2 := by
      intro σ hσ
      rw [← hDg, hη]
      exact st_rate_change h ht1 ht2 hε (fun s => hc.nonneg s p) hA.2 (fun σ hσ => (hp σ hσ).1)
        (fun σ hσ => (hp σ hσ).2) hσ
    have hnn : ∀ σ, 0 ≤ c σ p - c' σ p := fun σ => by linarith [hle σ p]
    refine ⟨fun σ hσ => ⟨?_, ?_⟩, ?_⟩
    · have := intervalIntegrable_reflPlan (j := p.1.2) (a := p.1.1) hm hb hpos
        (hc.isPlan_sec p.1) (hcI σ hσ)
      rw [← hsec p.1] at this
      exact this
    · change M2.abar ≤ wealth M2.y (M2.Dt 0) p.1.1 p.1.2 (sec c' p.1) σ p.2
      rw [hDg, hy, habar, hsec p.1]
      exact abar_le_wealth_reflPlan (Δ := 0) hm hb hpos (hc.isPlan_sec p.1) hσ hA.1 (hcI σ hσ)
        ⟨hσ, le_rfl⟩
    · obtain ⟨hg, hgle⟩ := integrableOn_Ici_of_bdd
        (g := fun σ => exp (-M2.R σ) * (c σ p - c' σ p)) (K := η)
        (fun σ _ => mul_nonneg (exp_pos _).le (hnn σ))
        (fun S hS => by
          have h1 := hcI S hS
          have h2 := intervalIntegrable_reflPlan (j := p.1.2) (a := p.1.1) hm hb hpos
            (hc.isPlan_sec p.1) h1
          rw [← hsec p.1] at h2
          exact (h1.sub h2).continuousOn_mul M2.continuous_R.neg.rexp.continuousOn)
        (fun S hS => by
          have hcut := integral_cut_eq (y := M1.y) (abar := M1.abar) (j := p.1.2) (a := p.1.1)
            hm hb hS hA.1 (hcI S hS) ⟨hS, le_rfl⟩
          have hell := ellR_le (y := M1.y) (abar := M1.abar) (j := p.1.2) (a := p.1.1)
            hm hb hη0 (hcI S hS) (fun σ hσ => hfe σ hσ.1) ⟨hS, le_rfl⟩
          rw [← hsec p.1] at hcut
          have e : ∫ τ in (0:ℝ)..S, exp (-M2.R τ) * (c τ p - c' τ p) =
              ∫ τ in (0:ℝ)..S, exp (-Dg M2.r τ) * (sec c p.1 τ p.2 - sec c' p.1 τ p.2) := rfl
          rw [e, hcut]; exact hell)
      have hcm : Measurable fun σ => c σ p := hc.meas.comp (measurable_id.prodMk measurable_const)
      have hcm' : Measurable fun σ => c' σ p := hP.meas.comp (measurable_id.prodMk measurable_const)
      have hle' : ∀ σ ∈ Ici (0:ℝ), exp (-(M1.ρ * σ)) * (c σ p - c' σ p) ≤
          exp (M1.rhat * M1.T) * (exp (-M2.R σ) * (c σ p - c' σ p)) := by
        intro σ hσ
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hnn σ)
        have := M2.exp_neg_rho_le ht2 hσ
        rwa [hρ, hrhat, hT] at this
      have hI : IntegrableOn (fun σ => exp (-(M1.ρ * σ)) * (c σ p - c' σ p)) (Ici 0) := by
        refine (hg.const_mul (exp (M1.rhat * M1.T))).mono'
          ((by fun_prop : Measurable fun σ : ℝ => exp (-(M1.ρ * σ))).mul
            (hcm.sub hcm')).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with σ hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (hnn σ))]
        exact hle' σ hσ
      refine ⟨hI, le_trans (setIntegral_mono_on hI (hg.const_mul _) measurableSet_Ici hle') ?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hgle (exp_pos _).le
  -- feasibility under `M2`
  have hF : M2.PFeasI ν c' := by
    rw [PFeasI, st_popP_congr h.symm ν]
    filter_upwards [hpath] with p hp using hp.1
  -- the payoff
  obtain ⟨hpc, hic⟩ := M1.JI_ne_bot hJ
  have hdisc := (M1.discCons ht1 hsupp hc hf).1
  have hcutm : Measurable fun q : ℝ × (IState × Path) =>
      exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2) :=
    (measurable_fst.const_mul M1.ρ).neg.exp.mul (hc.meas.sub hP.meas)
  have hcutI : Integrable (fun q : ℝ × (IState × Path) =>
      exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2)) (M1.pmeasI ν) := by
    refine hdisc.mono' hcutm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (exp_pos _).le (by linarith [hle q.1 q.2]))]
    exact mul_le_mul_of_nonneg_left (by linarith [hle q.1 q.2, hP.nonneg q.1 q.2]) (exp_pos _).le
  have hcutle : ∫ q, exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2) ∂(M1.pmeasI ν) ≤
      exp (M1.rhat * M1.T) * η := by
    rw [pmeasI, integral_prod_symm _ hcutI]
    have h1 := integral_mono_ae hcutI.integral_prod_right
      (integrable_const (μ := M1.popP ν) (exp (M1.rhat * M1.T) * η))
      (hpath.mono fun p hp => hp.2.2)
    rwa [integral_const, probReal_univ, one_smul] at h1
  have hposq : ∀ᵐ q ∂(M1.pmeasI ν), 1 ≤ M1.γ → 0 < c q.1 q.2 := by
    by_cases hγ : 1 ≤ M1.γ
    · filter_upwards [hpc hγ] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  have hutil : ∀ᵐ q ∂(M1.pmeasI ν), M1.prun c q - M1.zlo ^ (-M1.γ) *
      (exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2)) ≤ M1.prun c' q ∧
      M1.prun c' q ≤ M1.prun c q := by
    filter_upwards [hposq] with q hq
    have hd := M1.dispInc_ge (state q.2.1.2 q.1 q.2.2) (hrr q.1)
    obtain ⟨h1, h2⟩ := util_cut M1.hγ (hc.nonneg q.1 q.2) hq M1.zlo_pos hd
      (0 ≤ q.1 ∧ ellR M1.y M2.r M1.abar q.2.1.2 q.2.1.1 (sec c q.2.1) q.1 q.2.2 =
        GR M1.y M2.r M1.abar q.2.1.2 q.2.1.1 (sec c q.2.1) q.1 q.2.2)
    have hcq : c' q.1 q.2 = c q.1 q.2 - if (0 ≤ q.1 ∧ ellR M1.y M2.r M1.abar q.2.1.2 q.2.1.1
        (sec c q.2.1) q.1 q.2.2 = GR M1.y M2.r M1.abar q.2.1.2 q.2.1.1 (sec c q.2.1) q.1 q.2.2)
        then max (c q.1 q.2 - (M1.y (state q.2.1.2 q.1 q.2.2) + M2.r q.1 * M1.abar)) 0
        else 0 := by
      rw [hc']; rfl
    rw [← hcq] at h1 h2
    have he := exp_pos (-(M1.ρ * q.1))
    unfold prun
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1 he.le]
    · exact mul_le_mul_of_nonneg_left h2 he.le
  have hiE : Integrable (M1.prun c') (M1.pmeasI ν) := by
    refine (hic.abs.add (hcutI.const_mul (M1.zlo ^ (-M1.γ)))).mono'
      (M1.measurable_prun hP.meas).aestronglyMeasurable ?_
    filter_upwards [hutil] with q hq
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    have hz : 0 ≤ M1.zlo ^ (-M1.γ) := Real.rpow_nonneg M1.zlo_pos.le _
    have hcut0 : 0 ≤ exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2) :=
      mul_nonneg (exp_pos _).le (by linarith [hle q.1 q.2])
    rw [abs_le]; constructor
    · have := neg_abs_le (M1.prun c q)
      nlinarith [hq.1]
    · have := le_abs_self (M1.prun c q)
      nlinarith [hq.2, mul_nonneg hz hcut0]
  have hpE : M1.PPos (M1.pmeasI ν) c' := by
    intro hγ
    filter_upwards [hpc hγ] with q hq
    exact lt_of_lt_of_le (lt_min hq M1.zlo_pos) (hge q.1 q.2)
  refine ⟨hP, hF, ?_, ?_⟩
  · rw [M1.JI_eq hpE hiE]; exact EReal.coe_ne_bot _
  · rw [M1.JI_eq hpE hiE, M1.JI_eq hpc hic, EReal.toReal_coe, EReal.toReal_coe]
    have hint : ∫ q, (M1.prun c q - M1.zlo ^ (-M1.γ) *
        (exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2))) ∂(M1.pmeasI ν) ≤
        ∫ q, M1.prun c' q ∂(M1.pmeasI ν) :=
      integral_mono_ae (hic.sub (hcutI.const_mul _)) hiE (hutil.mono fun q hq => hq.1)
    have hA : Integrable (fun q : ℝ × (IState × Path) => M1.zlo ^ (-M1.γ) *
        (exp (-(M1.ρ * q.1)) * (c q.1 q.2 - c' q.1 q.2))) (M1.pmeasI ν) := hcutI.const_mul _
    rw [integral_sub hic hA, integral_const_mul] at hint
    have hz : 0 ≤ M1.zlo ^ (-M1.γ) := Real.rpow_nonneg M1.zlo_pos.le _
    have := mul_le_mul_of_nonneg_left hcutle hz
    rw [hη] at this
    linarith

end Reflect

/-! ## Uniform convergence of uniformly Lipschitz functions -/

/-- **Pointwise convergence of uniformly Lipschitz functions on `[a, b]` is uniform.** -/
theorem st_tendstoUniformlyOn_of_lip {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ n, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f n x - f n y| ≤ L * |x - y|)
    (hg : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |g x - g y| ≤ L * |x - y|)
    (hconv : ∀ x ∈ Icc a b, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    TendstoUniformlyOn f g atTop (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases lt_or_ge b a with hab | hab
  · exact Eventually.of_forall fun n x hx => absurd (le_trans hx.1 hx.2) (not_le.mpr hab)
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) * (3 * (L + 1)) / ε)
  have hK1 : (0:ℝ) < (K : ℝ) + 1 := by positivity
  obtain ⟨h, hh⟩ : ∃ h, h = (b - a) / ((K : ℝ) + 1) := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg (by linarith) hK1.le
  have hhK : h * ((K : ℝ) + 1) = b - a := by rw [hh]; field_simp
  have hhε : 3 * (L + 1) * h < ε := by
    rw [hh, ← mul_div_assoc, div_lt_iff₀ hK1]
    have := (div_lt_iff₀ hε).mp hK
    nlinarith
  have hgrid : ∀ i ∈ Finset.range (K + 2), a + (i : ℝ) * h ∈ Icc a b := by
    intro i hi
    have hi' : (i : ℝ) ≤ (K : ℝ) + 1 := by
      have := Finset.mem_range.mp hi; exact_mod_cast Nat.lt_succ_iff.mp this
    refine ⟨by nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)], ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hi' hh0]
  have hev : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (K + 2),
      |f n (a + (i : ℝ) * h) - g (a + (i : ℝ) * h)| < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have := Metric.tendsto_nhds.mp (hconv _ (hgrid i hi)) (ε / 3) (by positivity)
    exact this.mono fun n hn => by rwa [Real.dist_eq] at hn
  filter_upwards [hev] with n hn x hx
  -- the grid point below `x`
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · -- `a = b`
    have hab' : b - a = 0 := by rw [← hhK, ← h0, zero_mul]
    have hxa : x = a := by linarith [hx.1, hx.2]
    have := hn 0 (Finset.mem_range.mpr (by omega))
    simp only [Nat.cast_zero, zero_mul, add_zero] at this
    rw [hxa, Real.dist_eq, abs_sub_comm]; linarith
  · obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊(x - a) / h⌋₊ := ⟨_, rfl⟩
    have hq0 : 0 ≤ (x - a) / h := div_nonneg (by linarith [hx.1]) hpos.le
    have hil : (i : ℝ) ≤ (x - a) / h := by rw [hi]; exact Nat.floor_le hq0
    have hiu : (x - a) / h < (i : ℝ) + 1 := by rw [hi]; exact Nat.lt_floor_add_one _
    have hik : i < K + 2 := by
      have h1 : (x - a) / h ≤ (K : ℝ) + 1 := by
        rw [div_le_iff₀ hpos]; nlinarith [hx.2]
      have h2 : (i : ℝ) < (K : ℝ) + 2 := by linarith
      exact_mod_cast h2
    have hxi : |x - (a + (i : ℝ) * h)| ≤ h := by
      rw [le_div_iff₀ hpos] at hil
      rw [div_lt_iff₀ hpos] at hiu
      rw [abs_le]; constructor <;> nlinarith
    have hgi := hgrid i (Finset.mem_range.mpr hik)
    have h1 := hg x hx _ hgi
    have h2 := hf n _ hgi x hx
    have h3 := hn i (Finset.mem_range.mpr hik)
    rw [abs_sub_comm (a + (i : ℝ) * h) x] at h2
    rw [Real.dist_eq]
    have hLh : L * |x - (a + (i : ℝ) * h)| ≤ L * h := mul_le_mul_of_nonneg_left hxi hL
    calc |g x - f n x| ≤ |g x - g (a + (i : ℝ) * h)| +
          |g (a + (i : ℝ) * h) - f n (a + (i : ℝ) * h)| +
          |f n (a + (i : ℝ) * h) - f n x| := by
          have := abs_sub_le (g x) (g (a + (i : ℝ) * h)) (f n x)
          have := abs_sub_le (g (a + (i : ℝ) * h)) (f n (a + (i : ℝ) * h)) (f n x)
          linarith
      _ < ε := by
          rw [abs_sub_comm (g _) (f n _)]
          nlinarith

/-- A sequence `ε_n → 0` bounding a uniformly convergent difference on `[0, T]`. -/
lemma st_eps_seq {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hR : TendstoUniformlyOn Rs R atTop (Icc 0 T))
    (hbdd : ∀ n, ∀ t ∈ Icc 0 T, |Rs n t - R t| ≤ B) :
    ∃ εn : ℕ → ℝ, Tendsto εn atTop (𝓝 0) ∧ ∀ n, ∀ t ∈ Icc 0 T, |Rs n t - R t| ≤ εn n := by
  have hne : ∀ n, ((fun t => |Rs n t - R t|) '' Icc 0 T).Nonempty :=
    fun n => (nonempty_Icc.mpr hT).image _
  have hbd : ∀ n, BddAbove ((fun t => |Rs n t - R t|) '' Icc 0 T) := by
    intro n; refine ⟨B, ?_⟩; rintro _ ⟨t, ht, rfl⟩; exact hbdd n t ht
  refine ⟨fun n => sSup ((fun t => |Rs n t - R t|) '' Icc 0 T), ?_,
    fun n t ht => le_csSup (hbd n) (mem_image_of_mem _ ht)⟩
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hR (δ / 2) (by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have h0 : 0 ≤ sSup ((fun t => |Rs n t - R t|) '' Icc 0 T) :=
    le_trans (abs_nonneg _) (le_csSup (hbd n) (mem_image_of_mem _ (left_mem_Icc.mpr hT)))
  have h1 : sSup ((fun t => |Rs n t - R t|) '' Icc 0 T) ≤ δ / 2 := by
    refine csSup_le (hne n) ?_
    rintro _ ⟨t, ht, rfl⟩
    have := hN n hn t ht
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-! ## Lemma 21: the optimal plans converge -/

/-- A plan feasible under `M1` keeps wealth under `M2` above `a̲ - e^{R₂(σ)} η`. -/
lemma st_near_feasible {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ht1 : M1.Tail)
    (ht2 : M2.Tail) {ε : ℝ} (hε : ∀ t ∈ Icc 0 M1.T, |M1.R t - M2.R t| ≤ ε)
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M1.Supp ν A0)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M1.PFeasI ν c) :
    ∀ᵐ p ∂(M2.popP ν), ∀ σ, 0 ≤ σ → IntervalIntegrable (fun s => c s p) volume 0 σ ∧
      M2.abar - exp (M2.R σ) * ((exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar))) ≤ M2.pw c σ p := by
  have hy : M2.y = M1.y := by rw [← h]
  have habar : M2.abar = M1.abar := by rw [← h]
  rw [← st_popP_congr h ν]
  filter_upwards [hf, M1.ae_popP_of_ae hsupp] with p hp hA σ hσ
  refine ⟨(hp σ hσ).1, ?_⟩
  have h1 := st_rate_change h ht1 ht2 hε (fun s => hc.nonneg s p) hA.2
    (fun σ hσ => (hp σ hσ).1) (fun σ hσ => (hp σ hσ).2) hσ
  have e := M1.wealth_affine (M2.Dt 0) p.1.1 (p.1.1 + (exp ε - 1) * (2 * M1.Yb + (A0 - M1.abar)))
    p.1.2 (sec c p.1) σ p.2
  rw [e, M2.Dt0_eq] at h1
  have hpw : M2.pw c σ p = wealth M1.y (M2.Dt 0) p.1.1 p.1.2 (sec c p.1) σ p.2 := by
    unfold pw; rw [hy]
  rw [hpw, habar]
  linarith

set_option maxHeartbeats 4000000 in
-- the Komlós limit, its feasibility, payoff bound and identification elaborate slowly
/-- **Lemma 21 (stability in the rate path), for the optimal plans.** Let the models `Ms n` have
the primitives of `M` and tails `r∞`, with cumulative returns converging uniformly on `[0, T]`,
and let `cs n` and `c` be optimal plans on `[0, ∞)` under `Ms n` and `M` for the law `ν`.
Every subsequence of `cs` has a further subsequence such that, along every subsequence of it,
the Cesàro means converge to `c` almost everywhere. -/
theorem lemma21_subseq {M : Model} (htail : M.Tail) {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives) (htails : ∀ n, (Ms n).Tail)
    (hR : TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T))
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {cs : ℕ → ℝ → IState × Path → ℝ} (hcs : ∀ n, IsPPlan (cs n))
    (hfs : ∀ n, (Ms n).PFeasI ν (cs n)) (hbs : ∀ n, (Ms n).JI ν (cs n) ≠ ⊥)
    (hopts : ∀ n, (Ms n).JI ν (cs n) = (Ms n).VI ν)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) (hb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ' : ℕ → ℕ, StrictMono ψ' →
      ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cesaro (fun k => cs (ψ (φ (ψ' k)))) N q.1 q.2)
        atTop (𝓝 (c q.1 q.2)) := by
  intro ψ hψ
  have hT : ∀ n, (Ms n).T = M.T := fun n => by rw [hprim n]
  have hrhat : ∀ n, (Ms n).rhat = M.rhat := fun n => by rw [hprim n]
  have habar : ∀ n, (Ms n).abar = M.abar := fun n => by rw [hprim n]
  have hρ : ∀ n, (Ms n).ρ = M.ρ := fun n => by rw [hprim n]
  have hsupps : ∀ n, (Ms n).Supp ν A0 := fun n => st_Supp_congr (hprim n).symm hsupp
  -- the bound `ε_n` on `|R_n - R|`
  have hRb : ∀ (M' : Model) t, t ∈ Icc 0 M.T → M'.rhat = M.rhat → |M'.R t| ≤ M.rhat * M.T := by
    intro M' t ht hr
    have := M'.R_lip t 0
    rw [M'.R_zero, sub_zero, sub_zero, abs_of_nonneg ht.1, hr] at this
    exact le_trans this (mul_le_mul_of_nonneg_left ht.2 M.rhat_nonneg)
  have hbdd : ∀ n, ∀ t ∈ Icc 0 M.T, |(Ms n).R t - M.R t| ≤ 2 * (M.rhat * M.T) := by
    intro n t ht
    have h1 := hRb (Ms n) t ht (hrhat n)
    have h2 := hRb M t ht rfl
    calc |(Ms n).R t - M.R t| ≤ |(Ms n).R t| + |M.R t| := abs_sub _ _
      _ ≤ 2 * (M.rhat * M.T) := by linarith
  obtain ⟨εn, hεn, hεb⟩ := st_eps_seq M.hT.le hR hbdd
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * M.Yb + (A0 - M.abar) := ⟨_, rfl⟩
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → ℝ, η = fun n => (exp (εn n) - 1) * K := ⟨_, rfl⟩
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℕ → ℝ, κ = fun n =>
      M.zlo ^ (-M.γ) * (exp (M.rhat * M.T) * ((exp (εn n) - 1) * K)) := ⟨_, rfl⟩
  have hη : Tendsto η atTop (𝓝 0) := by
    rw [hηdef]
    have := ((continuous_exp.tendsto 0).comp hεn).sub_const 1
    rw [exp_zero, sub_self] at this
    simpa using this.mul_const K
  have hκ : Tendsto κ atTop (𝓝 0) := by
    rw [hκdef]
    have := ((continuous_exp.tendsto 0).comp hεn).sub_const 1
    rw [exp_zero, sub_self] at this
    simpa using ((this.mul_const K).const_mul (exp (M.rhat * M.T))).const_mul (M.zlo ^ (-M.γ))
  -- Komlós along `ψ`
  obtain ⟨φ, hφ, cbar, hcb, hconv⟩ := st_komlos M hsupp (Ms := fun k => Ms (ψ k))
    (fun k => hprim (ψ k)) (fun k => htails (ψ k)) (fun k => hcs (ψ k)) (fun k => hfs (ψ k))
  have hsub : StrictMono fun k => ψ (φ k) := hψ.comp hφ
  -- near feasibility of each plan under `M`
  have hnear : ∀ n, ∀ᵐ p ∂(M.popP ν), ∀ σ, 0 ≤ σ →
      IntervalIntegrable (fun s => cs n s p) volume 0 σ ∧
        M.abar - exp (M.R σ) * η n ≤ M.pw (cs n) σ p := by
    intro n
    have h := st_near_feasible (M1 := Ms n) (M2 := M) (hprim n) (htails n) htail (ε := εn n)
      (fun t ht => by rw [hT n] at ht; exact hεb n t ht) (hsupps n) (hcs n) (hfs n)
    rw [st_Yb_congr (hprim n), habar n] at h
    rw [hηdef, hK]; exact h
  -- the Cesàro means are nearly feasible under `M`
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, δ = fun N =>
      (∑ k ∈ Finset.range (N + 1), η (ψ (φ k))) / (N + 1) := ⟨_, rfl⟩
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h1 := (hη.comp hsub.tendsto_atTop).cesaro.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    rw [hδdef]
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    rw [div_eq_inv_mul]
  have hnearC : ∀ᵐ p ∂(M.popP ν), ∀ N σ, 0 ≤ σ →
      IntervalIntegrable (fun s => cesaro (fun k => cs (ψ (φ k))) N s p) volume 0 σ ∧
        M.abar - exp (M.R σ) * δ N ≤ M.pw (cesaro (fun k => cs (ψ (φ k))) N) σ p := by
    filter_upwards [ae_all_iff.mpr fun k => hnear (ψ (φ k))] with p hp N σ hσ
    refine ⟨?_, ?_⟩
    · have : IntervalIntegrable (∑ k ∈ Finset.range (N + 1), fun s => cs (ψ (φ k)) s p)
          volume 0 σ := IntervalIntegrable.sum _ fun k _ => (hp k σ hσ).1
      rw [Finset.sum_fn] at this
      exact this.div_const _
    · rw [M.pw_cesaro N σ p fun k => (hp k σ hσ).1, le_div_iff₀ (by positivity), hδdef]
      simp only
      calc (M.abar - exp (M.R σ) * ((∑ k ∈ Finset.range (N + 1), η (ψ (φ k))) / (N + 1))) *
            (N + 1) = ∑ k ∈ Finset.range (N + 1), (M.abar - exp (M.R σ) * η (ψ (φ k))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]
            field_simp
            push_cast; ring
        _ ≤ ∑ k ∈ Finset.range (N + 1), M.pw (cs (ψ (φ k))) σ p :=
            Finset.sum_le_sum fun k _ => (hp k σ hσ).2
  -- the limit plan is feasible under `M`
  have hconv0 : ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cesaro (fun k => cs (ψ (φ k))) N q.1 q.2)
      atTop (𝓝 (cbar q.1 q.2)) := hconv id strictMono_id
  have hcP : ∀ N, IsPPlan (cesaro (fun k => cs (ψ (φ k))) N) :=
    fun N => isPPlan_cesaro (fun k => hcs (ψ (φ k))) N
  have hfb : M.PFeasI ν cbar := M.st_pfeasI_limit hcP hδ hnearC hcb hconv0
  -- the payoffs
  obtain ⟨S, hS⟩ : ∃ S, S = (M.JI ν c).toReal := ⟨_, rfl⟩
  have hVt := M.VI_ne_top htail hsupp
  have hJt : M.JI ν c ≠ ⊤ := by rw [hopt]; exact hVt
  have hbM : ∀ n, M.JI ν (cs n) ≠ ⊥ := fun n => by rw [← st_JI_congr (hprim n)]; exact hbs n
  have hVMs : ∀ n, S - κ n ≤ (M.JI ν (cs n)).toReal := by
    intro n
    obtain ⟨hP', hF', hb', hle'⟩ := st_recover (M1 := M) (M2 := Ms n) (hprim n).symm htail
      (htails n) (ε := εn n) (fun t ht => by rw [abs_sub_comm]; exact hεb n t ht) hsupp hc hf hb
    have h1 : (Ms n).JI ν (M.stRefl (Ms n).r c) ≤ (Ms n).VI ν := (Ms n).JI_le_VI hP' hF'
    rw [st_JI_congr (hprim n)] at h1
    have hVt' := (Ms n).VI_ne_top (htails n) (hsupps n)
    have hJt' : M.JI ν (M.stRefl (Ms n).r c) ≠ ⊤ := ne_top_of_le_ne_top hVt' h1
    have h2 := EReal.toReal_le_toReal h1 hb' hVt'
    have h3 : (M.JI ν (cs n)).toReal = ((Ms n).VI ν).toReal := by
      rw [← st_JI_congr (hprim n), hopts n]
    rw [h3, hS, hκdef, hK]
    simp only
    linarith
  obtain ⟨δ', hδ'def⟩ : ∃ δ' : ℕ → ℝ, δ' = fun N =>
      (∑ k ∈ Finset.range (N + 1), κ (ψ (φ k))) / (N + 1) := ⟨_, rfl⟩
  have hδ' : Tendsto δ' atTop (𝓝 0) := by
    have h1 := (hκ.comp hsub.tendsto_atTop).cesaro.comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun N => ?_
    rw [hδ'def]
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]
    rw [div_eq_inv_mul]
  have hJC := fun N => M.JI_cesaro (ν := ν) (fun k => hcs (ψ (φ k))) (fun k => hbM (ψ (φ k))) N
  have hSN : ∀ N, S - δ' N ≤ (M.JI ν (cesaro (fun k => cs (ψ (φ k))) N)).toReal := by
    intro N
    refine le_trans ?_ (hJC N).2
    rw [hδ'def, le_div_iff₀ (by positivity)]
    simp only
    rw [sub_mul, div_mul_cancel₀ _ (by positivity : ((N : ℝ) + 1) ≠ 0)]
    calc S * (N + 1) - ∑ k ∈ Finset.range (N + 1), κ (ψ (φ k)) =
          ∑ k ∈ Finset.range (N + 1), (S - κ (ψ (φ k))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ∑ k ∈ Finset.range (N + 1), (M.JI ν (cs (ψ (φ k)))).toReal :=
          Finset.sum_le_sum fun k _ => hVMs (ψ (φ k))
  -- discounted consumption of the Cesàro means
  have hdisc1 : ∀ n, Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      cs n q.1 q.2) (M.pmeasI ν) ∧ ∫ q, exp (-(M.ρ * q.1)) * cs n q.1 q.2 ∂(M.pmeasI ν) ≤
        exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) := by
    intro n
    have h := (Ms n).discCons (htails n) (hsupps n) (hcs n) (hfs n)
    rw [st_pmeasI_congr (hprim n), hρ n, hrhat n, hT n, habar n, st_Yb_congr (hprim n)] at h
    exact h
  have hdisc : ∀ N, Integrable (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
      cesaro (fun k => cs (ψ (φ k))) N q.1 q.2) (M.pmeasI ν) ∧
      ∫ q, exp (-(M.ρ * q.1)) * cesaro (fun k => cs (ψ (φ k))) N q.1 q.2 ∂(M.pmeasI ν) ≤
        exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) := by
    intro N
    have e : (fun q : ℝ × (IState × Path) => exp (-(M.ρ * q.1)) *
        cesaro (fun k => cs (ψ (φ k))) N q.1 q.2) = fun q =>
        (∑ k ∈ Finset.range (N + 1), exp (-(M.ρ * q.1)) * cs (ψ (φ k)) q.1 q.2) / (N + 1) := by
      funext q; unfold cesaro; rw [mul_div_assoc', Finset.mul_sum]
    rw [e]
    have hI : Integrable (fun q : ℝ × (IState × Path) =>
        ∑ k ∈ Finset.range (N + 1), exp (-(M.ρ * q.1)) * cs (ψ (φ k)) q.1 q.2) (M.pmeasI ν) :=
      integrable_finsetSum _ fun k _ => (hdisc1 (ψ (φ k))).1
    refine ⟨hI.div_const _, ?_⟩
    rw [integral_div, integral_finsetSum _ fun k _ => (hdisc1 (ψ (φ k))).1,
      div_le_iff₀ (by positivity)]
    calc ∑ k ∈ Finset.range (N + 1), ∫ q, exp (-(M.ρ * q.1)) * cs (ψ (φ k)) q.1 q.2
          ∂(M.pmeasI ν) ≤ ∑ _k ∈ Finset.range (N + 1),
            exp (M.rhat * M.T) * ((A0 - M.abar) + M.Yb) :=
          Finset.sum_le_sum fun k _ => (hdisc1 (ψ (φ k))).2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- the payoff of the limit plan
  obtain ⟨hbb, hSle⟩ := M.st_JI_limit htail hsupp hcP hdisc (fun N => (hJC N).1) hδ' hSN hcb hfb
    hconv0
  have hJb2 : M.JI ν cbar = M.VI ν := by
    refine le_antisymm (M.JI_le_VI hcb hfb) ?_
    have hJt2 : M.JI ν cbar ≠ ⊤ := ne_top_of_le_ne_top hVt (M.JI_le_VI hcb hfb)
    rw [← hopt, ← EReal.coe_toReal hJt hb, ← EReal.coe_toReal hJt2 hbb, ← hS]
    exact EReal.coe_le_coe_iff.mpr hSle
  have hae := M.optI_unique hc hcb hf hfb hb hopt hJb2 hVt
  refine ⟨φ, hφ, fun ψ' hψ' => ?_⟩
  filter_upwards [hconv ψ' hψ', hae] with q h1 h2
  rw [h2]; exact h1

/-! ## Step 1: returns and the propensity converge uniformly on `[0, T]` -/

/-- **Lemma 21, Step 1 for returns.** Cumulative returns that converge at each date of `[0, T]`
converge uniformly on `[0, T]`, because they are `r̂`-Lipschitz. -/
theorem lemma21_R_uniform {M : Model} {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives)
    (hR : ∀ t ∈ Icc 0 M.T, Tendsto (fun n => (Ms n).R t) atTop (𝓝 (M.R t))) :
    TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T) := by
  have hrhat : ∀ n, (Ms n).rhat = M.rhat := fun n => by rw [hprim n]
  refine st_tendstoUniformlyOn_of_lip M.rhat_nonneg (fun n x _ y _ => ?_)
    (fun x _ y _ => M.R_lip x y) hR
  have := (Ms n).R_lip x y; rwa [hrhat n] at this

/-- The propensities of two models with close returns are close on `[0, T]`. -/
lemma st_mr_diff {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (ht1 : M1.Tail)
    (ht2 : M2.Tail) {ε : ℝ} (hε : ∀ t ∈ Icc 0 M1.T, |M1.R t - M2.R t| ≤ ε) {t : ℝ}
    (ht : t ∈ Icc 0 M1.T) :
    |M2.mr t - M1.mr t| ≤ M1.Lth * (exp (|1 - M1.γ| / M1.γ * (2 * ε)) - 1) := by
  have hT : M2.T = M1.T := by rw [← h]
  have hγ : M2.γ = M1.γ := by rw [← h]
  have hρ : M2.ρ = M1.ρ := by rw [← h]
  have hrh : M2.rhat = M1.rhat := by rw [← h]
  have hL : M2.Lth = M1.Lth := by unfold Lth; rw [hρ, hγ, hrh]
  have ht2' : t ∈ Icc 0 M2.T := by rw [hT]; exact ht
  have hm1 := mr_pos ht1 ht
  have hm2 := mr_pos ht2 ht2'
  have hm2le := mr_le ht2 ht2'
  rw [hL] at hm2le
  have hI1 := integrableOn_exp_Th ht1 ht
  have hI2 := integrableOn_exp_Th ht2 ht2'
  have hD1 := M1.integral_exp_Th t
  have hD2 := M2.integral_exp_Th t
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = exp (|1 - M1.γ| / M1.γ * (2 * ε)) - 1 := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by
    have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0 ⟨le_rfl, M1.hT.le⟩)
    rw [hθ]
    have : 0 ≤ |1 - M1.γ| / M1.γ * (2 * ε) := by have := M1.hγ; positivity
    linarith [one_le_exp this]
  -- the comparison of the discount factors
  have hpt : ∀ s ∈ Ioi t, |exp (-(M2.Th s - M2.Th t)) - exp (-(M1.Th s - M1.Th t))| ≤
      θ * exp (-(M1.Th s - M1.Th t)) := by
    intro s hs
    have hd1 := st_R_diff_le h ht1 ht2 hε (le_trans ht.1 (le_of_lt hs))
    have hd2 := st_R_diff_le h ht1 ht2 hε ht.1
    obtain ⟨d, hd⟩ : ∃ d, d = (1 - M1.γ) / M1.γ * ((M2.R s - M1.R s) - (M2.R t - M1.R t)) :=
      ⟨_, rfl⟩
    have e : exp (-(M2.Th s - M2.Th t)) = exp (-(M1.Th s - M1.Th t)) * exp d := by
      rw [← exp_add]; congr 1
      unfold Th; rw [hρ, hγ, hd]
      have := M1.hγ.ne'
      field_simp; ring
    have hdb : |d| ≤ |1 - M1.γ| / M1.γ * (2 * ε) := by
      rw [hd, abs_mul, abs_div, abs_of_pos M1.hγ]
      refine mul_le_mul_of_nonneg_left ?_ (by have := M1.hγ; positivity)
      calc |(M2.R s - M1.R s) - (M2.R t - M1.R t)| ≤ |M2.R s - M1.R s| + |M2.R t - M1.R t| :=
            abs_sub _ _
        _ ≤ ε + ε := by
            rw [abs_sub_comm (M2.R s), abs_sub_comm (M2.R t)]; exact add_le_add hd1 hd2
        _ = 2 * ε := by ring
    have e2 : exp (-(M1.Th s - M1.Th t)) * exp d - exp (-(M1.Th s - M1.Th t)) =
        exp (-(M1.Th s - M1.Th t)) * (exp d - 1) := by ring
    rw [e, e2, abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (by rw [hθ]; exact st_abs_exp_sub_one_le hdb) (exp_pos _).le
  have hDdiff : |(M2.mr t)⁻¹ - (M1.mr t)⁻¹| ≤ θ * (M1.mr t)⁻¹ := by
    rw [← hD1, ← hD2, ← integral_sub hI2 hI1, ← integral_const_mul]
    refine le_trans (abs_integral_le_integral_abs) (setIntegral_mono_on (hI2.sub hI1).abs
      (hI1.const_mul θ) measurableSet_Ioi fun s hs => ?_)
    exact hpt s hs
  have e : M2.mr t - M1.mr t = ((M1.mr t)⁻¹ - (M2.mr t)⁻¹) * M1.mr t * M2.mr t := by
    field_simp
  rw [e, abs_mul, abs_mul, abs_of_pos hm1, abs_of_pos hm2, abs_sub_comm]
  calc |(M2.mr t)⁻¹ - (M1.mr t)⁻¹| * M1.mr t * M2.mr t ≤ θ * (M1.mr t)⁻¹ * M1.mr t * M2.mr t := by
        gcongr
    _ = θ * M2.mr t := by field_simp
    _ ≤ θ * M1.Lth := mul_le_mul_of_nonneg_left hm2le hθ0
    _ = M1.Lth * (exp (|1 - M1.γ| / M1.γ * (2 * ε)) - 1) := by rw [hθ]; ring

/-- **Lemma 21, Step 1 for the propensity.** If returns converge uniformly on `[0, T]`, so does
`m_r`. -/
theorem lemma21_mr_uniform {M : Model} (htail : M.Tail) {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives) (htails : ∀ n, (Ms n).Tail)
    (hR : TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T)) :
    TendstoUniformlyOn (fun n => (Ms n).mr) M.mr atTop (Icc 0 M.T) := by
  have hrhat : ∀ n, (Ms n).rhat = M.rhat := fun n => by rw [hprim n]
  have hbdd : ∀ n, ∀ t ∈ Icc 0 M.T, |(Ms n).R t - M.R t| ≤ 2 * (M.rhat * M.T) := by
    intro n t ht
    have h1 := (Ms n).R_lip t 0
    have h2 := M.R_lip t 0
    rw [(Ms n).R_zero, sub_zero, sub_zero, abs_of_nonneg ht.1, hrhat n] at h1
    rw [M.R_zero, sub_zero, sub_zero, abs_of_nonneg ht.1] at h2
    have h3 : M.rhat * t ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left ht.2 M.rhat_nonneg
    calc |(Ms n).R t - M.R t| ≤ |(Ms n).R t| + |M.R t| := abs_sub _ _
      _ ≤ 2 * (M.rhat * M.T) := by linarith
  obtain ⟨εn, hεn, hεb⟩ := st_eps_seq M.hT.le hR hbdd
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have h1 : Tendsto (fun n => |1 - M.γ| / M.γ * (2 * εn n)) atTop (𝓝 0) := by
    have := (hεn.const_mul 2).const_mul (|1 - M.γ| / M.γ)
    rwa [mul_zero, mul_zero] at this
  have h2 : Tendsto (fun n => exp (|1 - M.γ| / M.γ * (2 * εn n))) atTop (𝓝 1) := by
    have := (continuous_exp.tendsto 0).comp h1
    rwa [exp_zero] at this
  have hlim : Tendsto (fun n => M.Lth * (exp (|1 - M.γ| / M.γ * (2 * εn n)) - 1)) atTop
      (𝓝 0) := by
    have := (h2.sub_const 1).const_mul M.Lth
    rwa [sub_self, mul_zero] at this
  filter_upwards [(Metric.tendsto_nhds.mp hlim) δ hδ] with n hn t ht
  rw [Real.dist_eq, sub_zero] at hn
  have h1 := st_mr_diff (hprim n).symm htail (htails n) (ε := εn n)
    (fun t ht => by rw [abs_sub_comm]; exact hεb n t ht) ht
  rw [Real.dist_eq, abs_sub_comm]
  change |(Ms n).mr t - M.mr t| < δ
  exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) hn)

/-! ## Aggregate consumption converges weakly on `[0, T]` -/

/-- A real sequence converges to `L` if every subsequence has a further subsequence whose Cesàro
means converge to `L`. -/
lemma st_tendsto_of_subseq_cesaro {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun N => (∑ k ∈ Finset.range (N + 1), a (ψ (φ k))) / (N + 1)) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  by_contra hne
  rw [Metric.tendsto_atTop] at hne
  push Not at hne
  obtain ⟨ε, hε, hfreq⟩ := hne
  have hf : ∃ᶠ n in atTop, L + ε ≤ a n ∨ a n ≤ L - ε := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hd⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rw [Real.dist_eq] at hd
    rcases le_abs'.mp hd with h1 | h1
    · right; linarith
    · left; linarith
  rw [Filter.frequently_or_distrib] at hf
  have hmean : ∀ (ψ : ℕ → ℕ) (B : ℝ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∀ k, sgn * B ≤ sgn * a (ψ k)) → ∀ (φ : ℕ → ℕ) N,
        sgn * B ≤ sgn * ((∑ k ∈ Finset.range (N + 1), a (ψ (φ k))) / (N + 1)) := by
    intro ψ B sgn _ hk φ N
    rw [mul_div_assoc', le_div_iff₀ (by positivity), Finset.mul_sum]
    calc sgn * B * (N + 1) = ∑ _k ∈ Finset.range (N + 1), sgn * B := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ k ∈ Finset.range (N + 1), sgn * a (ψ (φ k)) := Finset.sum_le_sum fun k _ => hk (φ k)
  rcases hf with hf | hf
  · obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hf
    obtain ⟨φ, -, hlim⟩ := h ψ hψ
    have h1 := hmean ψ (L + ε) 1 (Or.inl rfl) (fun k => by linarith [hP k]) φ
    have h2 : L + ε ≤ L := ge_of_tendsto' hlim fun N => by linarith [h1 N]
    linarith
  · obtain ⟨ψ, hψ, hP⟩ := extraction_of_frequently_atTop hf
    obtain ⟨φ, -, hlim⟩ := h ψ hψ
    have h1 := hmean ψ (L - ε) (-1) (Or.inr rfl) (fun k => by linarith [hP k]) φ
    have h2 : L ≤ L - ε := le_of_tendsto' hlim fun N => by linarith [h1 N]
    linarith

/-- A property of households holds almost everywhere on dates and households. -/
lemma st_ae_pmeasI_of_ae {M : Model} {ν : Measure IState} [IsProbabilityMeasure ν]
    {P : IState × Path → Prop}
    (h : ∀ᵐ p ∂(M.popP ν), P p) : ∀ᵐ q ∂(M.pmeasI ν), P q.2 := by
  rw [ae_iff] at h ⊢
  have e : {q : ℝ × (IState × Path) | ¬P q.2} = univ ×ˢ {p | ¬P p} := by ext q; simp
  rw [e, pmeasI, Measure.prod_prod, h, mul_zero]

/-- The bound on optimal consumption on `[0, T]` given by (14). -/
noncomputable def Cbar (M : Model) (A0 : ℝ) : ℝ :=
  M.Lth * (exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) + M.y true * (M.KR / M.rinf))

lemma st_Cbar_congr {M1 M2 : Model} (h : M1.toPrimitives = M2.toPrimitives) (A0 : ℝ) :
    M1.Cbar A0 = M2.Cbar A0 := by
  have hL : M1.Lth = M2.Lth := by unfold Lth; rw [h]
  unfold Cbar KR; rw [hL, h]

/-- **Optimal consumption is bounded on `[0, T]`**, by the upper bound (14) of Lemma 20. -/
lemma st_cons_bound {M : Model} (ht : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c)
    (hf : M.PFeasI ν c) (hJb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ M.Cbar A0 := by
  have hup := lemma20_upper ht hsupp hc hf hJb hopt
  have hw : ∀ᵐ q ∂(M.pmeasI ν), ∀ σ ∈ Icc 0 M.T,
      M.pw c σ q.2 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) := by
    refine st_ae_pmeasI_of_ae (P := fun p => ∀ σ ∈ Icc 0 M.T,
      M.pw c σ p ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T)) ?_
    filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA σ hσ
    exact (M.lemma19_i_path (le_max_right A0 0) (le_trans hA.2 (le_max_left A0 0))
      (c := sec c p.1) (ω := p.2) (j := p.1.2) (fun s => hc.nonneg s _)
      (hp M.T M.hT.le).1).1 σ hσ
  filter_upwards [hup, hw] with q h1 h2 hq
  have hm := mr_le ht hq
  have hm0 := mr_nonneg (M := M) q.1
  have hH := le_trans (Hum_le ht hq (state q.2.1.2 q.1 q.2.2))
    (mul_le_mul_of_nonneg_left (M.pvUnitM_le ht hq) (M.y_nonneg true))
  have hpw := h2 q.1 hq
  have hpos : 0 ≤ exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) +
      M.y true * (M.KR / M.rinf) := by
    have := M.y_nonneg true
    have : 0 ≤ M.KR / M.rinf := div_nonneg (exp_pos _).le M.hrinf.le
    have : 0 ≤ max A0 0 := le_max_right _ _
    have : 0 ≤ M.T := M.hT.le
    positivity
  calc c q.1 q.2 ≤ M.mr q.1 * (M.pw c q.1 q.2 + M.Hum (state q.2.1.2 q.1 q.2.2) q.1) := h1 hq
    _ ≤ M.mr q.1 * (exp (M.rhat * M.T) * (max A0 0 + M.y true * M.T) +
          M.y true * (M.KR / M.rinf)) := mul_le_mul_of_nonneg_left (add_le_add hpw hH) hm0
    _ ≤ M.Cbar A0 := mul_le_mul_of_nonneg_right hm hpos

set_option maxHeartbeats 2000000 in
-- the dominated convergence step elaborates slowly
/-- **Lemma 21: the optimal plans converge weakly star in `L^∞([0, T] × Ω)`.** Under the
hypotheses of `lemma21_subseq`, `∫∫ ξ c_n → ∫∫ ξ c` over `[0, T] × Ω` for every `ξ` integrable
on `[0, T] × Ω`. -/
theorem lemma21_cons_weakStar {M : Model} (htail : M.Tail) {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives) (htails : ∀ n, (Ms n).Tail)
    (hR : TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T))
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {cs : ℕ → ℝ → IState × Path → ℝ} (hcs : ∀ n, IsPPlan (cs n))
    (hfs : ∀ n, (Ms n).PFeasI ν (cs n)) (hbs : ∀ n, (Ms n).JI ν (cs n) ≠ ⊥)
    (hopts : ∀ n, (Ms n).JI ν (cs n) = (Ms n).VI ν)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) (hb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) {ξ : ℝ × (IState × Path) → ℝ} (hξ : Integrable ξ (M.pmeasT ν)) :
    Tendsto (fun n => ∫ q, ξ q * cs n q.1 q.2 ∂(M.pmeasT ν)) atTop
      (𝓝 (∫ q, ξ q * c q.1 q.2 ∂(M.pmeasT ν))) := by
  have hT : ∀ n, (Ms n).T = M.T := fun n => by rw [hprim n]
  have hsupps : ∀ n, (Ms n).Supp ν A0 := fun n => st_Supp_congr (hprim n).symm hsupp
  have hξm : AEStronglyMeasurable ξ (M.pmeasT ν) := hξ.aestronglyMeasurable
  -- the bound on `[0, T]`
  have hbn : ∀ n, ∀ᵐ q ∂(M.pmeasT ν), cs n q.1 q.2 ≤ M.Cbar A0 := by
    intro n
    have h := st_cons_bound (htails n) (hsupps n) (hcs n) (hfs n) (hbs n) (hopts n)
    rw [st_pmeasI_congr (hprim n), hT n, st_Cbar_congr (hprim n)] at h
    filter_upwards [ae_mono (M.lk_pmeasT_le ν) h, M.lk_ae_pmeasT ν] with q h1 h2 using h1 h2
  have hbound : Integrable (fun q : ℝ × (IState × Path) => ‖ξ q‖ * M.Cbar A0) (M.pmeasT ν) :=
    hξ.norm.mul_const _
  have hI : ∀ n, Integrable (fun q : ℝ × (IState × Path) => ξ q * cs n q.1 q.2) (M.pmeasT ν) := by
    intro n
    refine hbound.mono' (hξm.mul (hcs n).meas.aestronglyMeasurable) ?_
    filter_upwards [hbn n] with q hq
    rw [norm_mul, Real.norm_eq_abs (cs n _ _), abs_of_nonneg ((hcs n).nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  refine st_tendsto_of_subseq_cesaro fun ψ hψ => ?_
  obtain ⟨φ', hφ', hconv⟩ := lemma21_subseq htail hprim htails hR hsupp hcs hfs hbs hopts hc hf hb
    hopt ψ hψ
  refine ⟨φ', hφ', ?_⟩
  have hconvT : ∀ᵐ q ∂(M.pmeasT ν), Tendsto (fun N => cesaro (fun k => cs (ψ (φ' k))) N q.1 q.2)
      atTop (𝓝 (c q.1 q.2)) := ae_mono (M.lk_pmeasT_le ν) (hconv id strictMono_id)
  have hall : ∀ᵐ q ∂(M.pmeasT ν), ∀ n, cs n q.1 q.2 ≤ M.Cbar A0 := ae_all_iff.mpr hbn
  have hlim := tendsto_integral_of_dominated_convergence
    (F := fun N q => ξ q * cesaro (fun k => cs (ψ (φ' k))) N q.1 q.2)
    (f := fun q => ξ q * c q.1 q.2) _
    (fun N => hξm.mul
      (isPPlan_cesaro (fun k => hcs (ψ (φ' k))) N).meas.aestronglyMeasurable)
    hbound
    (fun N => by
      filter_upwards [hall] with q hq
      rw [norm_mul, Real.norm_eq_abs (cesaro _ N _ _),
        abs_of_nonneg ((isPPlan_cesaro (fun k => hcs (ψ (φ' k))) N).nonneg _ _)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      unfold cesaro
      rw [div_le_iff₀ (by positivity)]
      calc ∑ n ∈ Finset.range (N + 1), cs (ψ (φ' n)) q.1 q.2 ≤
            ∑ _n ∈ Finset.range (N + 1), M.Cbar A0 := Finset.sum_le_sum fun n _ => hq _
        _ = M.Cbar A0 * (N + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring)
    (by filter_upwards [hconvT] with q hq using hq.const_mul _)
  refine hlim.congr fun N => ?_
  have e : (fun q : ℝ × (IState × Path) => ξ q * cesaro (fun k => cs (ψ (φ' k))) N q.1 q.2) =
      fun q => (∑ k ∈ Finset.range (N + 1), ξ q * cs (ψ (φ' k)) q.1 q.2) / (N + 1) := by
    funext q; unfold cesaro; rw [mul_div_assoc', Finset.mul_sum]
  change ∫ q, ξ q * cesaro (fun k => cs (ψ (φ' k))) N q.1 q.2 ∂(M.pmeasT ν) = _
  rw [e, integral_div, integral_finsetSum _ fun k _ => hI _]

/-- **Lemma 21: aggregate consumption converges weakly on `[0, T]`.** Under the hypotheses of
`lemma21_subseq`, for every `φ` integrable on `[0, T]`,
`∫₀ᵀ φ(t) E[c_n(t)] dt → ∫₀ᵀ φ(t) E[c(t)] dt`. This is `lemma21_cons_weakStar` for
`ξ(t, ω) = φ(t)`. -/
theorem lemma21_cons_weak {M : Model} (htail : M.Tail) {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives) (htails : ∀ n, (Ms n).Tail)
    (hR : TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T))
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {cs : ℕ → ℝ → IState × Path → ℝ} (hcs : ∀ n, IsPPlan (cs n))
    (hfs : ∀ n, (Ms n).PFeasI ν (cs n)) (hbs : ∀ n, (Ms n).JI ν (cs n) ≠ ⊥)
    (hopts : ∀ n, (Ms n).JI ν (cs n) = (Ms n).VI ν)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) (hb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Icc 0 M.T)) :
    Tendsto (fun n => ∫ t in Icc 0 M.T, φ t * ∫ p, cs n t p ∂(M.popP ν)) atTop
      (𝓝 (∫ t in Icc 0 M.T, φ t * ∫ p, c t p ∂(M.popP ν))) := by
  have hT : ∀ n, (Ms n).T = M.T := fun n => by rw [hprim n]
  have hsupps : ∀ n, (Ms n).Supp ν A0 := fun n => st_Supp_congr (hprim n).symm hsupp
  have hφm : AEStronglyMeasurable φ (volume.restrict (Icc 0 M.T)) := hφ.aestronglyMeasurable
  -- the bound on `[0, T]`
  have hbn : ∀ n, ∀ᵐ q ∂(M.pmeasT ν), cs n q.1 q.2 ≤ M.Cbar A0 := by
    intro n
    have h := st_cons_bound (htails n) (hsupps n) (hcs n) (hfs n) (hbs n) (hopts n)
    rw [st_pmeasI_congr (hprim n), hT n, st_Cbar_congr (hprim n)] at h
    filter_upwards [ae_mono (M.lk_pmeasT_le ν) h, M.lk_ae_pmeasT ν] with q h1 h2 using h1 h2
  have hbc : ∀ᵐ q ∂(M.pmeasT ν), c q.1 q.2 ≤ M.Cbar A0 := by
    have h := st_cons_bound htail hsupp hc hf hb hopt
    filter_upwards [ae_mono (M.lk_pmeasT_le ν) h, M.lk_ae_pmeasT ν] with q h1 h2 using h1 h2
  have hbound : Integrable (fun q : ℝ × (IState × Path) => ‖φ q.1‖ * M.Cbar A0) (M.pmeasT ν) :=
    (hφ.norm.mul_const _).comp_fst (M.popP ν)
  have hint : ∀ (f : ℝ → IState × Path → ℝ), IsPPlan f →
      (∀ᵐ q ∂(M.pmeasT ν), f q.1 q.2 ≤ M.Cbar A0) →
      Integrable (fun q : ℝ × (IState × Path) => φ q.1 * f q.1 q.2) (M.pmeasT ν) := by
    intro f hfp hfb
    refine hbound.mono' ((hφm.comp_fst).mul hfp.meas.aestronglyMeasurable) ?_
    filter_upwards [hfb] with q hq
    rw [norm_mul, Real.norm_eq_abs (f _ _), abs_of_nonneg (hfp.nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have hiter : ∀ (f : ℝ → IState × Path → ℝ), Integrable
      (fun q : ℝ × (IState × Path) => φ q.1 * f q.1 q.2) (M.pmeasT ν) →
      ∫ t in Icc 0 M.T, φ t * ∫ p, f t p ∂(M.popP ν) =
        ∫ q, φ q.1 * f q.1 q.2 ∂(M.pmeasT ν) := by
    intro f hfi
    rw [pmeasT, integral_prod _ hfi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    rw [integral_const_mul]
  rw [hiter c (hint c hc hbc)]
  refine (tendsto_congr fun n => (hiter (cs n) (hint (cs n) (hcs n) (hbn n))).symm).mp ?_
  exact lemma21_cons_weakStar htail hprim htails hR hsupp hcs hfs hbs hopts hc hf hb hopt
    (hφ.comp_fst (M.popP ν))

/-! ## Aggregate wealth converges uniformly on `[0, T]` -/

lemma st_ac_Ioc {M : Model} (ν : Measure IState) [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    (volume.restrict (uIoc 0 t)).prod (M.popP ν) ≪ M.pmeasI ν := by
  rw [uIoc_of_le ht]
  exact Measure.AbsolutelyContinuous.prod
    (Measure.restrict_mono (fun x (hx : x ∈ Ioc 0 t) => Set.mem_Ici.mpr (le_of_lt hx.1))
      le_rfl).absolutelyContinuous
    Measure.AbsolutelyContinuous.rfl

/-- **Aggregate wealth**, `E a(t) = e^{R(t)} (E a₀ + ∫₀ᵗ e^{-R} E(y - c))`, for a feasible plan that
is bounded on `[0, T]`. -/
lemma st_aggW {M : Model} {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {Cb : ℝ}
    (hb : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ Cb) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    ∫ p, M.pw c t p ∂(M.popP ν) = exp (M.R t) * (∫ p, p.1.1 ∂(M.popP ν) +
      ∫ s in (0:ℝ)..t, exp (-M.R s) * ∫ p, (M.y (state p.1.2 s p.2) - c s p) ∂(M.popP ν)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → IState × Path → ℝ,
      G = fun s p => exp (-M.R s) * (M.y (state p.1.2 s p.2) - c s p) := ⟨_, rfl⟩
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  have hGm : Measurable (Function.uncurry G) := by
    rw [hG]
    exact (M.continuous_R.measurable.comp measurable_fst).neg.exp.mul
      (((measurable_from_top (f := M.y)).comp hst).sub hc.meas)
  -- the bound on `(0, t] × households`
  have hbt : ∀ᵐ q ∂((volume.restrict (uIoc 0 t)).prod (M.popP ν)),
      ‖Function.uncurry G q‖ ≤ exp (M.rhat * M.T) * (M.y true + |Cb|) := by
    have h1 := (st_ac_Ioc (M := M) ν ht.1).ae_le hb
    have h2 : ∀ᵐ q ∂((volume.restrict (uIoc 0 t)).prod (M.popP ν)), q.1 ∈ uIoc 0 t := by
      have hm : MeasurableSet {q : ℝ × (IState × Path) | q.1 ∈ uIoc 0 t} :=
        measurable_fst measurableSet_uIoc
      rw [Measure.ae_prod_iff_ae_ae hm]
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      exact ae_of_all _ fun _ => hs
    filter_upwards [h1, h2] with q hq1 hq2
    rw [uIoc_of_le ht.1] at hq2
    have hqT : q.1 ∈ Icc 0 M.T := ⟨hq2.1.le, le_trans hq2.2 ht.2⟩
    have hcq := hq1 hqT
    have hc0 := hc.nonneg q.1 q.2
    have hexp : exp (-M.R q.1) ≤ exp (M.rhat * M.T) := by
      refine exp_le_exp.mpr (le_trans (M.neg_R_le q.1 hqT.1) ?_)
      exact mul_le_mul_of_nonneg_left hqT.2 M.rhat_nonneg
    rw [hG]
    change ‖exp (-M.R q.1) * (M.y (state q.2.1.2 q.1 q.2.2) - c q.1 q.2)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    have hy := M.y_le (state q.2.1.2 q.1 q.2.2)
    have hy0 := M.y_nonneg (state q.2.1.2 q.1 q.2.2)
    have habs : |M.y (state q.2.1.2 q.1 q.2.2) - c q.1 q.2| ≤ M.y true + |Cb| := by
      rw [abs_le]; constructor <;> linarith [le_abs_self Cb]
    exact mul_le_mul hexp habs (abs_nonneg _) (exp_pos _).le
  have hGI : Integrable (Function.uncurry G) ((volume.restrict (uIoc 0 t)).prod (M.popP ν)) := by
    have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) t)) := by
      rw [uIoc_of_le ht.1]; infer_instance
    exact Integrable.of_bound hGm.aestronglyMeasurable _ hbt
  have hswap := intervalIntegral_integral_swap hGI
  -- integrability of initial wealth
  have ha0 : Integrable (fun p : IState × Path => p.1.1) (M.popP ν) := by
    refine Integrable.of_bound measurable_fst.fst.aestronglyMeasurable (|M.abar| + |A0|) ?_
    filter_upwards [M.ae_popP_of_ae hsupp] with p hp
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le M.abar, le_abs_self A0, abs_nonneg M.abar,
      abs_nonneg A0, hp.1, hp.2]
  have hIG : Integrable (fun p => ∫ s in (0:ℝ)..t, G s p) (M.popP ν) := by
    have := hGI.integral_prod_right
    refine this.congr (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [uIoc_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  have e1 : (fun p => M.pw c t p) = fun p => exp (M.R t) * (p.1.1 + ∫ s in (0:ℝ)..t, G s p) := by
    funext p; rw [M.pw_eq, hG]
  rw [e1, integral_const_mul, integral_add ha0 hIG, ← hswap]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [hG]
  simp only
  rw [integral_const_mul]

/-- **A Lipschitz bound for wealth at prices of the starting date.** If `|D'| ≤ r̂` and
`|g| ≤ G` on `[0, T]`, then `t ↦ e^{D(t)} (A + ∫₀ᵗ e^{-D} g)` is Lipschitz on `[0, T]`. -/
lemma st_lip_wealth {D : ℝ → ℝ} {rh T A Gb : ℝ} (hrh : 0 ≤ rh) (hGbn : 0 ≤ Gb)
    (hD : ∀ t s, |D t - D s| ≤ rh * |t - s|) (hD0 : D 0 = 0) (hDc : Continuous D)
    {g : ℝ → ℝ} (hg : ∀ᵐ s, s ∈ Icc 0 T → |g s| ≤ Gb) (hgI : IntervalIntegrable g volume 0 T) :
    ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T,
      |exp (D t) * (A + ∫ s in (0:ℝ)..t, exp (-D s) * g s) -
        exp (D t') * (A + ∫ s in (0:ℝ)..t', exp (-D s) * g s)| ≤
      (rh * exp (rh * T) * (|A| + T * (exp (rh * T) * Gb)) + exp (rh * T) * (exp (rh * T) * Gb)) *
        |t - t'| := by
  intro t ht t' ht'
  have hT : 0 ≤ T := le_trans ht.1 ht.2
  have hDb : ∀ s ∈ Icc 0 T, |D s| ≤ rh * T := by
    intro s hs
    have := hD s 0
    rw [hD0, sub_zero, sub_zero, abs_of_nonneg hs.1] at this
    exact le_trans this (mul_le_mul_of_nonneg_left hs.2 hrh)
  have hE : ∀ s ∈ Icc 0 T, exp (-D s) ≤ exp (rh * T) := fun s hs =>
    exp_le_exp.mpr (le_trans (neg_le_abs _) (hDb s hs))
  have hGb : ∀ s ∈ Icc 0 T, |g s| ≤ Gb → ‖exp (-D s) * g s‖ ≤ exp (rh * T) * Gb := by
    intro s hs hgs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_mul (hE s hs) hgs (abs_nonneg _) (exp_pos _).le
  have hint : ∀ u ∈ Icc 0 T, ∀ w ∈ Icc 0 T,
      ‖∫ s in u..w, exp (-D s) * g s‖ ≤ exp (rh * T) * Gb * |w - u| := by
    intro u hu w hw
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    filter_upwards [hg] with s hs hsI
    have hsT : s ∈ Icc 0 T := by
      rcases le_total u w with h | h
      · rw [uIoc_of_le h] at hsI; exact ⟨le_trans hu.1 hsI.1.le, le_trans hsI.2 hw.2⟩
      · rw [uIoc_of_ge h] at hsI; exact ⟨le_trans hw.1 hsI.1.le, le_trans hsI.2 hu.2⟩
    exact hGb s hsT (hs hsT)
  have hgI' : ∀ u ∈ Icc 0 T, IntervalIntegrable (fun s => exp (-D s) * g s) volume 0 u := by
    intro u hu
    have : IntervalIntegrable g volume 0 u := hgI.mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl hu.2)
    exact this.continuousOn_mul hDc.neg.rexp.continuousOn
  have hX : |A + ∫ s in (0:ℝ)..t, exp (-D s) * g s| ≤ |A| + T * (exp (rh * T) * Gb) := by
    have h1 := hint 0 ⟨le_rfl, hT⟩ t ht
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    have hG0 : 0 ≤ exp (rh * T) * Gb := mul_nonneg (exp_pos _).le hGbn
    calc |A + ∫ s in (0:ℝ)..t, exp (-D s) * g s| ≤ |A| + |∫ s in (0:ℝ)..t, exp (-D s) * g s| :=
          abs_add_le _ _
      _ ≤ |A| + exp (rh * T) * Gb * t := by linarith
      _ ≤ |A| + T * (exp (rh * T) * Gb) := by nlinarith [ht.2]
  have hXX : |(A + ∫ s in (0:ℝ)..t, exp (-D s) * g s) - (A + ∫ s in (0:ℝ)..t', exp (-D s) * g s)| ≤
      exp (rh * T) * Gb * |t - t'| := by
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hgI' t ht)
      (hgI' t' ht'), ← Real.norm_eq_abs]
    exact hint t' ht' t ht
  have hexp : |exp (D t) - exp (D t')| ≤ exp (rh * T) * (rh * |t - t'|) := by
    have hl := lipschitzOn_exp (rh * T)
    have hmem : ∀ s ∈ Icc 0 T, D s ∈ Icc (-(rh * T)) (rh * T) := fun s hs =>
      abs_le.mp (hDb s hs)
    have := hl.dist_le_mul (D t) (hmem t ht) (D t') (hmem t' ht')
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (exp_pos _).le] at this
    exact le_trans this (mul_le_mul_of_nonneg_left (hD t t') (exp_pos _).le)
  have hexp' : exp (D t') ≤ exp (rh * T) := exp_le_exp.mpr (le_trans (le_abs_self _) (hDb t' ht'))
  have e : exp (D t) * (A + ∫ s in (0:ℝ)..t, exp (-D s) * g s) -
      exp (D t') * (A + ∫ s in (0:ℝ)..t', exp (-D s) * g s) =
      (exp (D t) - exp (D t')) * (A + ∫ s in (0:ℝ)..t, exp (-D s) * g s) +
        exp (D t') * ((A + ∫ s in (0:ℝ)..t, exp (-D s) * g s) -
          (A + ∫ s in (0:ℝ)..t', exp (-D s) * g s)) := by ring
  rw [e]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos (D t'))]
  have hA0 : 0 ≤ |A| + T * (exp (rh * T) * Gb) := le_trans (abs_nonneg _) hX
  have h1 := mul_le_mul hexp hX (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul hexp' hXX (abs_nonneg _) (exp_pos _).le
  nlinarith [abs_nonneg (t - t')]

/-- Integrals of aggregate consumption at prices of date zero, written as a pairing on `[0, T]`. -/
lemma st_int_split {M : Model} {ν : Measure IState} [IsProbabilityMeasure ν]
    {f : ℝ → IState × Path → ℝ} (hfp : IsPPlan f) {Cb : ℝ}
    (hbf : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → f q.1 q.2 ≤ Cb) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    ∫ s in (0:ℝ)..t, exp (-M.R s) * ∫ p, (M.y (state p.1.2 s p.2) - f s p) ∂(M.popP ν) =
      (∫ s in (0:ℝ)..t, exp (-M.R s) * ∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν)) -
        ∫ s in Icc 0 M.T, (if s ≤ t then exp (-M.R s) else 0) * ∫ p, f s p ∂(M.popP ν) := by
  -- the bound for almost every date
  have hs : ∀ᵐ s, s ∈ Icc 0 M.T → ∀ᵐ p ∂(M.popP ν), f s p ≤ Cb := by
    have h1 := Measure.ae_ae_of_ae_prod (show ∀ᵐ q ∂((volume.restrict (Ici (0:ℝ))).prod
      (M.popP ν)), q.1 ∈ Icc 0 M.T → f q.1 q.2 ≤ Cb from hbf)
    rw [ae_restrict_iff' measurableSet_Ici] at h1
    filter_upwards [h1] with s h hsT
    filter_upwards [h hsT.1] with p hp using hp hsT
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  have hYm : Measurable fun s => ∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν) := by
    have : StronglyMeasurable (Function.uncurry fun (s : ℝ) (p : IState × Path) =>
        M.y (state p.1.2 s p.2)) := ((measurable_from_top (f := M.y)).comp hst).stronglyMeasurable
    exact (this.integral_prod_right (ν := M.popP ν)).measurable
  have hFm : Measurable fun s => ∫ p, f s p ∂(M.popP ν) :=
    (hfp.meas.stronglyMeasurable.integral_prod_right (ν := M.popP ν)).measurable
  have hY : ∀ s, |∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν)| ≤ M.y true := by
    intro s
    have := norm_integral_le_of_norm_le_const (μ := M.popP ν)
      (f := fun p => M.y (state p.1.2 s p.2)) (C := M.y true) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have hF : ∀ᵐ s, s ∈ Icc 0 M.T → |∫ p, f s p ∂(M.popP ν)| ≤ |Cb| := by
    filter_upwards [hs] with s h hsT
    have := norm_integral_le_of_norm_le_const (μ := M.popP ν) (f := fun p => f s p) (C := |Cb|)
      (by filter_upwards [h hsT] with p hp
          rw [Real.norm_eq_abs, abs_of_nonneg (hfp.nonneg _ _)]; exact le_trans hp (le_abs_self _))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
  have hE : Continuous fun s => exp (-M.R s) := M.continuous_R.neg.rexp
  have hYI : IntervalIntegrable (fun s => exp (-M.R s) * ∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν))
      volume 0 t := by
    refine (intervalIntegrable_const (c := M.y true)).mono_fun ?_ ?_ |>.continuousOn_mul
      hE.continuousOn
    · exact hYm.aestronglyMeasurable
    · exact ae_of_all _ fun s => by
        change ‖∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν)‖ ≤ ‖M.y true‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg true)]; exact hY s
  have hFI : IntervalIntegrable (fun s => exp (-M.R s) * ∫ p, f s p ∂(M.popP ν)) volume 0 t := by
    refine (intervalIntegrable_const (c := |Cb|)).mono_fun hFm.aestronglyMeasurable ?_
      |>.continuousOn_mul hE.continuousOn
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hF] with s h hsI
    rw [uIoc_of_le ht.1] at hsI
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact h ⟨hsI.1.le, le_trans hsI.2 ht.2⟩
  -- the integrand splits for almost every date
  have hsplit : ∫ s in (0:ℝ)..t, exp (-M.R s) * ∫ p, (M.y (state p.1.2 s p.2) - f s p)
      ∂(M.popP ν) = ∫ s in (0:ℝ)..t, (exp (-M.R s) * ∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν) -
        exp (-M.R s) * ∫ p, f s p ∂(M.popP ν)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hs] with s h hsI
    rw [uIoc_of_le ht.1] at hsI
    have hsT : s ∈ Icc 0 M.T := ⟨hsI.1.le, le_trans hsI.2 ht.2⟩
    have hfs : Measurable fun p : IState × Path => f s p :=
      hfp.meas.comp (measurable_const.prodMk measurable_id)
    have hfi : Integrable (fun p => f s p) (M.popP ν) := by
      refine Integrable.of_bound hfs.aestronglyMeasurable |Cb| ?_
      filter_upwards [h hsT] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (hfp.nonneg _ _)]; exact le_trans hp (le_abs_self _)
    have hyi : Integrable (fun p : IState × Path => M.y (state p.1.2 s p.2)) (M.popP ν) := by
      refine Integrable.of_bound ((measurable_from_top (f := M.y)).comp
        (measurable_state_pop s)).aestronglyMeasurable (M.y true) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
    rw [integral_sub hyi hfi, mul_sub]
  rw [hsplit, intervalIntegral.integral_sub hYI hFI]
  congr 1
  -- the pairing with `1_{[0, t]} e^{-R}`
  rw [intervalIntegral.integral_of_le ht.1]
  have e1 : ∫ s in Icc 0 M.T, (if s ≤ t then exp (-M.R s) else 0) * ∫ p, f s p ∂(M.popP ν) =
      ∫ s in Icc 0 M.T, (Iic t).indicator (fun s => exp (-M.R s) * ∫ p, f s p ∂(M.popP ν)) s := by
    refine setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte]; rw [indicator_of_mem (mem_Iic.mpr hst)]
    · simp only [hst, ↓reduceIte]; rw [indicator_of_notMem (fun h => hst (mem_Iic.mp h)), zero_mul]
  rw [e1, setIntegral_indicator measurableSet_Iic,
    show Icc 0 M.T ∩ Iic t = Icc 0 t by
      ext s; simp only [mem_inter_iff, mem_Icc, mem_Iic]; constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 ht.2⟩, h2⟩]
  exact (setIntegral_congr_set Ioc_ae_eq_Icc)

set_option maxHeartbeats 1000000 in
-- the Lipschitz bounds and the pointwise limit elaborate slowly
/-- **Lemma 21: aggregate wealth converges uniformly on `[0, T]`.** Under the hypotheses of
`lemma21_subseq`, `E a_n(t) → E a(t)` uniformly on `[0, T]`. -/
theorem lemma21_wealth_uniform {M : Model} (htail : M.Tail) {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives) (htails : ∀ n, (Ms n).Tail)
    (hR : TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T))
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {cs : ℕ → ℝ → IState × Path → ℝ} (hcs : ∀ n, IsPPlan (cs n))
    (hfs : ∀ n, (Ms n).PFeasI ν (cs n)) (hbs : ∀ n, (Ms n).JI ν (cs n) ≠ ⊥)
    (hopts : ∀ n, (Ms n).JI ν (cs n) = (Ms n).VI ν)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) (hb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    TendstoUniformlyOn (fun n t => ∫ p, (Ms n).pw (cs n) t p ∂(M.popP ν))
      (fun t => ∫ p, M.pw c t p ∂(M.popP ν)) atTop (Icc 0 M.T) := by
  have hT : ∀ n, (Ms n).T = M.T := fun n => by rw [hprim n]
  have hrhat : ∀ n, (Ms n).rhat = M.rhat := fun n => by rw [hprim n]
  have hy : ∀ n, (Ms n).y = M.y := fun n => by rw [hprim n]
  have hsupps : ∀ n, (Ms n).Supp ν A0 := fun n => st_Supp_congr (hprim n).symm hsupp
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ p, p.1.1 ∂(M.popP ν) := ⟨_, rfl⟩
  obtain ⟨gs, hgs⟩ : ∃ gs : ℕ → ℝ → ℝ, gs = fun n s =>
      ∫ p, (M.y (state p.1.2 s p.2) - cs n s p) ∂(M.popP ν) := ⟨_, rfl⟩
  obtain ⟨gl, hgl⟩ : ∃ gl : ℝ → ℝ, gl = fun s =>
      ∫ p, (M.y (state p.1.2 s p.2) - c s p) ∂(M.popP ν) := ⟨_, rfl⟩
  have hgsa : ∀ n s, gs n s = ∫ p, (M.y (state p.1.2 s p.2) - cs n s p) ∂(M.popP ν) :=
    fun n s => by rw [hgs]
  have hgla : ∀ s, gl s = ∫ p, (M.y (state p.1.2 s p.2) - c s p) ∂(M.popP ν) :=
    fun s => by rw [hgl]
  obtain ⟨Gb, hGb⟩ : ∃ Gb, Gb = M.y true + M.Cbar A0 := ⟨_, rfl⟩
  have hCb0 : 0 ≤ M.Cbar A0 := by
    unfold Cbar
    have := M.y_nonneg true
    have : 0 ≤ M.KR / M.rinf := div_nonneg (exp_pos _).le M.hrinf.le
    have : 0 ≤ max A0 0 := le_max_right _ _
    have := M.hT.le
    have := M.Lth_pos.le
    positivity
  have hGb0 : 0 ≤ Gb := by rw [hGb]; linarith [M.y_nonneg true]
  -- bounds on `[0, T]`
  have hbn : ∀ n, ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → cs n q.1 q.2 ≤ M.Cbar A0 := by
    intro n
    have h := st_cons_bound (htails n) (hsupps n) (hcs n) (hfs n) (hbs n) (hopts n)
    rw [st_pmeasI_congr (hprim n), hT n, st_Cbar_congr (hprim n)] at h
    exact h
  have hbc := st_cons_bound htail hsupp hc hf hb hopt
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  have hgbound : ∀ f : ℝ → IState × Path → ℝ, IsPPlan f →
      (∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → f q.1 q.2 ≤ M.Cbar A0) →
      (∀ᵐ s, s ∈ Icc 0 M.T → |∫ p, (M.y (state p.1.2 s p.2) - f s p) ∂(M.popP ν)| ≤ Gb) ∧
      Measurable fun s => ∫ p, (M.y (state p.1.2 s p.2) - f s p) ∂(M.popP ν) := by
    intro f hfp hbf
    refine ⟨?_, ?_⟩
    · have h1 := Measure.ae_ae_of_ae_prod (show ∀ᵐ q ∂((volume.restrict (Ici (0:ℝ))).prod
        (M.popP ν)), q.1 ∈ Icc 0 M.T → f q.1 q.2 ≤ M.Cbar A0 from hbf)
      rw [ae_restrict_iff' measurableSet_Ici] at h1
      filter_upwards [h1] with s h hsT
      have := norm_integral_le_of_norm_le_const (μ := M.popP ν)
        (f := fun p => M.y (state p.1.2 s p.2) - f s p) (C := Gb) (by
          filter_upwards [h hsT.1] with p hp
          have h2 := hp hsT
          have h3 := hfp.nonneg s p
          have h4 := M.y_le (state p.1.2 s p.2)
          have h5 := M.y_nonneg (state p.1.2 s p.2)
          rw [Real.norm_eq_abs, abs_le, hGb]; constructor <;> linarith)
      rwa [probReal_univ, mul_one, Real.norm_eq_abs] at this
    · have : StronglyMeasurable (Function.uncurry fun (s : ℝ) (p : IState × Path) =>
          M.y (state p.1.2 s p.2) - f s p) :=
        (((measurable_from_top (f := M.y)).comp hst).sub hfp.meas).stronglyMeasurable
      exact (this.integral_prod_right (ν := M.popP ν)).measurable
  have hgI : ∀ g : ℝ → ℝ, Measurable g → (∀ᵐ s, s ∈ Icc 0 M.T → |g s| ≤ Gb) →
      IntervalIntegrable g volume 0 M.T := by
    intro g hgm hgb
    refine (intervalIntegrable_const (c := Gb)).mono_fun hgm.aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hgb] with s h hsI
    rw [uIoc_of_le M.hT.le] at hsI
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hGb0]
    exact h ⟨hsI.1.le, hsI.2⟩
  have hgsb : ∀ n, (∀ᵐ s, s ∈ Icc 0 M.T → |gs n s| ≤ Gb) ∧ Measurable (gs n) := by
    intro n
    obtain ⟨hb1, hm1⟩ := hgbound (cs n) (hcs n) (hbn n)
    refine ⟨?_, ?_⟩
    · filter_upwards [hb1] with s hs hsT; rw [hgsa]; exact hs hsT
    · rw [show gs n = fun s => ∫ p, (M.y (state p.1.2 s p.2) - cs n s p) ∂(M.popP ν) from
        funext (hgsa n)]; exact hm1
  have hglb : (∀ᵐ s, s ∈ Icc 0 M.T → |gl s| ≤ Gb) ∧ Measurable gl := by
    obtain ⟨hb1, hm1⟩ := hgbound c hc hbc
    refine ⟨?_, ?_⟩
    · filter_upwards [hb1] with s hs hsT; rw [hgla]; exact hs hsT
    · rw [show gl = fun s => ∫ p, (M.y (state p.1.2 s p.2) - c s p) ∂(M.popP ν) from
        funext hgla]; exact hm1
  -- the aggregate identities
  have hWn : ∀ n, ∀ t ∈ Icc 0 M.T, ∫ p, (Ms n).pw (cs n) t p ∂(M.popP ν) =
      exp ((Ms n).R t) * (A + ∫ s in (0:ℝ)..t, exp (-(Ms n).R s) * gs n s) := by
    intro n t ht
    have h := st_aggW (M := Ms n) (hsupps n) (hcs n)
      (st_cons_bound (htails n) (hsupps n) (hcs n) (hfs n) (hbs n) (hopts n))
      (t := t) (by rw [hT n]; exact ht)
    rw [st_popP_congr (hprim n), hy n] at h
    rw [h, hA]
    simp only [hgsa]
  have hWl : ∀ t ∈ Icc 0 M.T, ∫ p, M.pw c t p ∂(M.popP ν) =
      exp (M.R t) * (A + ∫ s in (0:ℝ)..t, exp (-M.R s) * gl s) := by
    intro t ht; rw [st_aggW hsupp hc hbc ht, hA]; simp only [hgla]
  -- Lipschitz bounds
  obtain ⟨Lw, hLw⟩ : ∃ Lw, Lw =
      M.rhat * exp (M.rhat * M.T) * (|A| + M.T * (exp (M.rhat * M.T) * Gb)) +
        exp (M.rhat * M.T) * (exp (M.rhat * M.T) * Gb) := ⟨_, rfl⟩
  have hLw0 : 0 ≤ Lw := by rw [hLw]; have := M.rhat_nonneg; have := M.hT.le; positivity
  have hlipn : ∀ n, ∀ x ∈ Icc 0 M.T, ∀ y ∈ Icc 0 M.T,
      |∫ p, (Ms n).pw (cs n) x p ∂(M.popP ν) - ∫ p, (Ms n).pw (cs n) y p ∂(M.popP ν)| ≤
        Lw * |x - y| := by
    intro n x hx y hy'
    obtain ⟨hb1, hm1⟩ := hgsb n
    rw [hWn n x hx, hWn n y hy', hLw]
    refine st_lip_wealth (D := (Ms n).R) (g := gs n) M.rhat_nonneg hGb0 (fun t s => ?_)
      (Ms n).R_zero (Ms n).continuous_R hb1 (hgI _ hm1 hb1) x hx y hy'
    have := (Ms n).R_lip t s; rwa [hrhat n] at this
  have hlipl : ∀ x ∈ Icc 0 M.T, ∀ y ∈ Icc 0 M.T,
      |∫ p, M.pw c x p ∂(M.popP ν) - ∫ p, M.pw c y p ∂(M.popP ν)| ≤ Lw * |x - y| := by
    intro x hx y hy'
    obtain ⟨hb1, hm1⟩ := hglb
    rw [hWl x hx, hWl y hy', hLw]
    exact st_lip_wealth (D := M.R) (g := gl) M.rhat_nonneg hGb0 (fun t s => M.R_lip t s) M.R_zero
      M.continuous_R hb1 (hgI _ hm1 hb1) x hx y hy'
  refine st_tendstoUniformlyOn_of_lip hLw0 hlipn hlipl (fun t ht => ?_)
  -- pointwise convergence at `t`
  rw [hWl t ht]
  refine (tendsto_congr fun n => (hWn n t ht).symm).mp ?_
  have hRt : Tendsto (fun n => (Ms n).R t) atTop (𝓝 (M.R t)) := hR.tendsto_at ht
  refine ((continuous_exp.tendsto _).comp hRt).mul (tendsto_const_nhds.add ?_)
  -- the integral term
  have hbdd : ∀ n, ∀ s ∈ Icc 0 M.T, |(Ms n).R s - M.R s| ≤ 2 * (M.rhat * M.T) := by
    intro n s hs
    have h1 := (Ms n).R_lip s 0
    have h2 := M.R_lip s 0
    rw [(Ms n).R_zero, sub_zero, sub_zero, abs_of_nonneg hs.1, hrhat n] at h1
    rw [M.R_zero, sub_zero, sub_zero, abs_of_nonneg hs.1] at h2
    have h3 : M.rhat * s ≤ M.rhat * M.T := mul_le_mul_of_nonneg_left hs.2 M.rhat_nonneg
    calc |(Ms n).R s - M.R s| ≤ |(Ms n).R s| + |M.R s| := abs_sub _ _
      _ ≤ 2 * (M.rhat * M.T) := by linarith
  obtain ⟨εn, hεn, hεb⟩ := st_eps_seq M.hT.le hR hbdd
  -- (a) the change of the deflator
  have ha : Tendsto (fun n => (∫ s in (0:ℝ)..t, exp (-(Ms n).R s) * gs n s) -
      ∫ s in (0:ℝ)..t, exp (-M.R s) * gs n s) atTop (𝓝 0) := by
    have hbnd : ∀ n, |(∫ s in (0:ℝ)..t, exp (-(Ms n).R s) * gs n s) -
        ∫ s in (0:ℝ)..t, exp (-M.R s) * gs n s| ≤
          (exp (M.rhat * M.T) * (exp (εn n) - 1) * Gb) * t := by
      intro n
      obtain ⟨hb1, hm1⟩ := hgsb n
      have hI := hgI _ hm1 hb1
      have hIt : IntervalIntegrable (fun s => gs n s) volume 0 t := hI.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le M.hT.le]; exact Icc_subset_Icc le_rfl ht.2)
      have hA1 : IntervalIntegrable (fun s => exp (-(Ms n).R s) * gs n s) volume 0 t :=
        hIt.continuousOn_mul ((Ms n).continuous_R.neg.rexp.continuousOn)
      have hA2 : IntervalIntegrable (fun s => exp (-M.R s) * gs n s) volume 0 t :=
        hIt.continuousOn_mul (M.continuous_R.neg.rexp.continuousOn)
      rw [← intervalIntegral.integral_sub hA1 hA2]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (a := 0) (b := t) (f := fun s => exp (-(Ms n).R s) * gs n s - exp (-M.R s) * gs n s)
        (C := exp (M.rhat * M.T) * (exp (εn n) - 1) * Gb) (by
          filter_upwards [hb1] with s hs hsI
          rw [uIoc_of_le ht.1] at hsI
          have hsT : s ∈ Icc 0 M.T := ⟨hsI.1.le, le_trans hsI.2 ht.2⟩
          have hg := hs hsT
          have hd := hεb n s hsT
          have hexp : |exp (-(Ms n).R s) - exp (-M.R s)| ≤
              exp (M.rhat * M.T) * (exp (εn n) - 1) := by
            have e : exp (-(Ms n).R s) - exp (-M.R s) =
                exp (-M.R s) * (exp (M.R s - (Ms n).R s) - 1) := by
              rw [mul_sub, ← exp_add, mul_one]; congr 2; ring
            rw [e, abs_mul, abs_of_pos (exp_pos _)]
            have h1 : exp (-M.R s) ≤ exp (M.rhat * M.T) := exp_le_exp.mpr (le_trans
              (M.neg_R_le s hsT.1) (mul_le_mul_of_nonneg_left hsT.2 M.rhat_nonneg))
            have h2 := st_abs_exp_sub_one_le (show |M.R s - (Ms n).R s| ≤ εn n by
              rw [abs_sub_comm]; exact hd)
            exact mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le
          rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul hexp ?_ (abs_nonneg _) (by
            have := exp_pos (M.rhat * M.T)
            have : 0 ≤ exp (εn n) - 1 := by
              have := le_trans (abs_nonneg _) hd
              linarith [one_le_exp this]
            positivity)
          exact hg)
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
      exact h1
    have hlim : Tendsto (fun n => (exp (M.rhat * M.T) * (exp (εn n) - 1) * Gb) * t) atTop
        (𝓝 0) := by
      have := ((((continuous_exp.tendsto 0).comp hεn).sub_const 1).const_mul
        (exp (M.rhat * M.T))).mul_const Gb |>.mul_const t
      simpa using this
    exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbnd n) hlim
  -- (b) the pairing with aggregate consumption
  have hb' : Tendsto (fun n => ∫ s in (0:ℝ)..t, exp (-M.R s) * gs n s) atTop
      (𝓝 (∫ s in (0:ℝ)..t, exp (-M.R s) * gl s)) := by
    have hsplitn : ∀ n, ∫ s in (0:ℝ)..t, exp (-M.R s) * gs n s =
        (∫ s in (0:ℝ)..t, exp (-M.R s) * ∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν)) -
          ∫ s in Icc 0 M.T, (if s ≤ t then exp (-M.R s) else 0) * ∫ p, cs n s p ∂(M.popP ν) := by
      intro n; simp only [hgsa]; exact st_int_split (hcs n) (hbn n) ht
    have hsplitl : ∫ s in (0:ℝ)..t, exp (-M.R s) * gl s =
        (∫ s in (0:ℝ)..t, exp (-M.R s) * ∫ p, M.y (state p.1.2 s p.2) ∂(M.popP ν)) -
          ∫ s in Icc 0 M.T, (if s ≤ t then exp (-M.R s) else 0) * ∫ p, c s p ∂(M.popP ν) := by
      simp only [hgla]; exact st_int_split hc hbc ht
    rw [hsplitl]
    refine (tendsto_congr fun n => (hsplitn n).symm).mp (tendsto_const_nhds.sub ?_)
    have hφ : IntegrableOn (fun s => if s ≤ t then exp (-M.R s) else 0) (Icc 0 M.T) := by
      refine Integrable.of_bound (C := exp (M.rhat * M.T)) ?_ ?_
      · exact (Measurable.ite measurableSet_Iic M.continuous_R.neg.rexp.measurable
          measurable_const).aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Icc]
        refine ae_of_all _ fun s hs => ?_
        by_cases hst : s ≤ t
        · simp only [hst, ↓reduceIte]
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          exact exp_le_exp.mpr (le_trans (M.neg_R_le s hs.1)
            (mul_le_mul_of_nonneg_left hs.2 M.rhat_nonneg))
        · simp only [hst, ↓reduceIte, norm_zero]; exact (exp_pos _).le
    exact lemma21_cons_weak htail hprim htails hR hsupp hcs hfs hbs hopts hc hf hb hopt hφ
  have := ha.add hb'
  rw [zero_add] at this
  refine this.congr fun n => ?_
  ring

/-! ## Lemma 21 -/

/-- **Lemma 21 (stability in the rate path)**, in sequence form, for the problem on `[0, ∞)`.
Let the models `Ms n` have the primitives of `M` and the tail `r∞` after `T`, with cumulative
returns `R_n(t) → R(t)` at each date of `[0, T]` (weak star convergence `r_n → r` in
`L^∞(0, T)` gives this), and let `cs n` and `c` be the optimal plans on `[0, ∞)` under `Ms n`
and `M` for the law `ν` of initial states. Then
1. `R_n → R` and `m_{r_n} → m_r` uniformly on `[0, T]`;
2. `c_n → c` weakly star in `L^∞([0, T] × Ω)`;
3. every subsequence of `c_n` has a further subsequence along every subsequence of which the
   Cesàro means converge to `c` almost everywhere on `[0, ∞) × Ω`;
4. aggregate consumption converges weakly on `[0, T]`: `∫₀ᵀ φ E c_n → ∫₀ᵀ φ E c` for every `φ`
   integrable on `[0, T]`;
5. aggregate wealth converges uniformly on `[0, T]`. -/
theorem lemma21_stability {M : Model} (htail : M.Tail) {Ms : ℕ → Model}
    (hprim : ∀ n, (Ms n).toPrimitives = M.toPrimitives) (htails : ∀ n, (Ms n).Tail)
    (hR : ∀ t ∈ Icc 0 M.T, Tendsto (fun n => (Ms n).R t) atTop (𝓝 (M.R t)))
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    {cs : ℕ → ℝ → IState × Path → ℝ} (hcs : ∀ n, IsPPlan (cs n))
    (hfs : ∀ n, (Ms n).PFeasI ν (cs n)) (hbs : ∀ n, (Ms n).JI ν (cs n) ≠ ⊥)
    (hopts : ∀ n, (Ms n).JI ν (cs n) = (Ms n).VI ν)
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) (hb : M.JI ν c ≠ ⊥)
    (hopt : M.JI ν c = M.VI ν) :
    (TendstoUniformlyOn (fun n => (Ms n).R) M.R atTop (Icc 0 M.T) ∧
      TendstoUniformlyOn (fun n => (Ms n).mr) M.mr atTop (Icc 0 M.T)) ∧
    (∀ ξ : ℝ × (IState × Path) → ℝ, Integrable ξ (M.pmeasT ν) →
      Tendsto (fun n => ∫ q, ξ q * cs n q.1 q.2 ∂(M.pmeasT ν)) atTop
        (𝓝 (∫ q, ξ q * c q.1 q.2 ∂(M.pmeasT ν)))) ∧
    (∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ψ' : ℕ → ℕ, StrictMono ψ' →
      ∀ᵐ q ∂(M.pmeasI ν), Tendsto (fun N => cesaro (fun k => cs (ψ (φ (ψ' k)))) N q.1 q.2)
        atTop (𝓝 (c q.1 q.2))) ∧
    (∀ φ : ℝ → ℝ, IntegrableOn φ (Icc 0 M.T) →
      Tendsto (fun n => ∫ t in Icc 0 M.T, φ t * ∫ p, cs n t p ∂(M.popP ν)) atTop
        (𝓝 (∫ t in Icc 0 M.T, φ t * ∫ p, c t p ∂(M.popP ν)))) ∧
    TendstoUniformlyOn (fun n t => ∫ p, (Ms n).pw (cs n) t p ∂(M.popP ν))
      (fun t => ∫ p, M.pw c t p ∂(M.popP ν)) atTop (Icc 0 M.T) := by
  have hRu := lemma21_R_uniform hprim hR
  exact ⟨⟨hRu, lemma21_mr_uniform htail hprim htails hRu⟩,
    fun ξ hξ => lemma21_cons_weakStar htail hprim htails hRu hsupp hcs hfs hbs hopts hc hf hb
      hopt hξ,
    lemma21_subseq htail hprim htails hRu hsupp hcs hfs hbs hopts hc hf hb hopt,
    fun φ hφ => lemma21_cons_weak htail hprim htails hRu hsupp hcs hfs hbs hopts hc hf hb hopt
      hφ,
    lemma21_wealth_uniform htail hprim htails hRu hsupp hcs hfs hbs hopts hc hf hb hopt⟩

end Model

end MFG.Household
