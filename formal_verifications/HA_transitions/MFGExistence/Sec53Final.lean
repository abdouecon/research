import MFGExistence.Lemma15
import MFGExistence.Dynkin15
import MFGExistence.Prop16Model
import MFGExistence.Theorem17Model

/-!
# Lemma 15, Proposition 16 and Theorem 17 for the model, from Assumption 2

* `Model.lemma15`: **Lemma 15** of the paper, with `a̲ = 0`, `γ ≤ 1` and Assumption 2
  (`Model.Assumption2`), for the model: `Lemma15Stmt P`. It combines `Model.lemma15_of_dynkin`
  with Dynkin's formula along the optimal path (`Model.dynkinAt_of_feedback`).
* `Model.prop16_model`: **Proposition 16**, with `a̲ = 0`, `γ ≤ 1` and Assumption 2:
  `Prop16Stmt P`, from Lemma 15 (`Model.prop16_of_lemma15`); at the limit, by continuity,
  `Model.prop16_model_limit`.
* `Model.theorem17_model`: **Theorem 17**, with `a̲ = 0`, `γ ≤ 1` and Assumption 2, from
  Proposition 16 (`Model.theorem17_of_prop16`), for equilibria in the sense of Definition 1.

Assumption 2 is v13's parts (a) to (d), with the clause v14 adds to part (a), that `∂ₐv_j`
extends continuously to `[0, ∞) × [0, T)` (`Model.Assumption2.ext_a`); only the statements at the
limit use it: Proposition 16 at `a = 0` (`Model.prop16_model_limit`) and Theorem 17 for households
that start at the limit when the paths separate at date `0`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology MFG.Band

namespace Model

/-- **Lemma 15 (the response to future rates shrinks with the horizon), for the model.** With
`a̲ = 0` and `γ ≤ 1`, under Assumption 2: for every continuous rate path, date `t ∈ [0, T)`,
state `(a, j)` with `a > 0` and optimal plan from there, consumption responds to a direction `h`
that vanishes after some `T' < T` by `∫_t^T h(s) G_t(s) ds / u''(c_j(a, t))`, where
`G_t(s) = E_t[e^{-∫_t^s ξ} N(s) 1{s < τ}]` is nonnegative, nonincreasing in `s`, and strictly
decreasing on every `[s, s']` with `ℙ_t(τ > s') > 0`. -/
theorem lemma15 {P : Primitives} (habar : P.abar = 0) (hγ1 : P.γ ≤ 1) (A2 : Assumption2 P) :
    Lemma15Stmt P :=
  lemma15_of_dynkin (fun _M habar _t _a _j ht ha _c hc hf hfeed hcc hcd _f _fa _ft hfc hfac
    hftc hfd => dynkinAt_of_feedback habar ht ha hc hf hfeed hcc hcd hfc hfac hftc hfd)
    habar hγ1 A2

/-- **Proposition 16 (gross substitutes at the starting date), for the model.** With `a̲ = 0`
and `γ ≤ 1`, under Assumption 2: for continuous rate paths `r¹` and `r²` that equal `r∞` after
`T` and satisfy `R²(t₀, t) ≥ R¹(t₀, t)` on `[t₀, T]`, `c_j(a, t₀; r²) ≤ c_j(a, t₀; r¹)` at every
state with `a > 0`, strictly if `R²(t₀, t) > R¹(t₀, t)` at dates `t` arbitrarily close to `t₀`. -/
theorem prop16_model {P : Primitives} (habar : P.abar = 0) (hγ1 : P.γ ≤ 1)
    (A2 : Assumption2 P) : Prop16Stmt P :=
  prop16_of_lemma15 habar (lemma15 habar hγ1 A2)

/-- Under Assumption 2 (with `a̲ = 0`), consumption at a date `t₀ ∈ [0, T)` has a limit as wealth
falls to the limit, `c_j(0, t₀) = lim_{a↓0} c_j(a, t₀) ≥ 0`, because `∂ₐv_j` extends continuously
to the limit (part (a)) and the extension is positive there. -/
theorem cfun_limit_of_A2 {P : Primitives} (A2 : Assumption2 P) {M : Model}
    (hP : M.toPrimitives.SameEcon P) (hM : M.ContPath) (habar : M.abar = 0) (j : Bool) {t0 : ℝ}
    (ht0 : t0 ∈ Ico 0 M.T) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun a : ℝ => M.cfun j a t0) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨m, hmc, hmeq⟩ := A2.ext_a M hP hM j
  have h0 : ((0 : ℝ), t0) ∈ Ici M.abar ×ˢ Ico 0 M.T := ⟨show M.abar ≤ 0 by rw [habar], ht0⟩
  have hseq : Tendsto (fun a : ℝ => ((a, t0) : ℝ × ℝ)) (𝓝[>] 0)
      (𝓝[Ici M.abar ×ˢ Ico 0 M.T] (0, t0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact ⟨show M.abar ≤ a by rw [habar]; exact (mem_Ioi.mp ha).le, ht0⟩
  have hlim0 := (hmc (0, t0) h0).tendsto.comp hseq
  have hlim : Tendsto (fun a : ℝ => m a t0) (𝓝[>] 0) (𝓝 (m 0 t0)) := by
    simpa only [Function.comp_def] using hlim0
  have hm0 : 0 < m 0 t0 := by
    have hpos1 : 0 < M.vderiv j 1 t0 :=
      M.vderiv_pos ht0.1 ht0.2 (by rw [habar]; exact one_pos) j
    refine lt_of_lt_of_le hpos1 (ge_of_tendsto hlim ?_)
    filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with a ha
    rw [hmeq (a, t0) ⟨show M.abar < a by rw [habar]; exact ha.1, ht0⟩]
    exact M.vderiv_antitone ht0.1 ht0.2 j (show M.abar < a by rw [habar]; exact ha.1)
      (show M.abar < 1 by rw [habar]; exact one_pos) ha.2.le
  refine ⟨m 0 t0 ^ (-1 / M.γ), (rpow_pos_of_pos hm0 _).le, ?_⟩
  refine (hlim.rpow_const (Or.inl hm0.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change m a t0 ^ (-1 / M.γ) = M.vderiv j a t0 ^ (-1 / M.γ)
  rw [hmeq (a, t0) ⟨show M.abar < a by rw [habar]; exact mem_Ioi.mp ha, ht0⟩]

/-- **Proposition 16 at the limit**, "and by continuity at `a = 0`": under the hypotheses of
Proposition 16, `c_j(0, t₀; r²) ≤ c_j(0, t₀; r¹)`, where `c_j(0, t₀) = lim_{a↓0} c_j(a, t₀)`
exists by part (a) of Assumption 2. -/
theorem prop16_model_limit {P : Primitives} (habar : P.abar = 0) (hγ1 : P.γ ≤ 1)
    (A2 : Assumption2 P) {M1 M2 : Model} (h1 : M1.toPrimitives.SameEcon P)
    (h2 : M2.toPrimitives.SameEcon P) (hc1 : M1.ContPath) (hc2 : M2.ContPath) {t0 : ℝ}
    (ht0 : t0 ∈ Ico 0 P.T)
    (hord : ∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, M2.r u) (j : Bool) :
    ∃ L1 L2 : ℝ, Tendsto (fun a : ℝ => M1.cfun j a t0) (𝓝[>] 0) (𝓝 L1) ∧
      Tendsto (fun a : ℝ => M2.cfun j a t0) (𝓝[>] 0) (𝓝 L2) ∧ L2 ≤ L1 := by
  have hT1 : M1.T = P.T := h1.2.2.2.2.2.2
  have hT2 : M2.T = P.T := h2.2.2.2.2.2.2
  have ha1 : M1.abar = 0 := h1.2.2.2.2.1.trans habar
  have ha2 : M2.abar = 0 := h2.2.2.2.2.1.trans habar
  obtain ⟨L1, -, hL1⟩ := cfun_limit_of_A2 A2 h1 hc1 ha1 j (by rw [hT1]; exact ht0)
  obtain ⟨L2, -, hL2⟩ := cfun_limit_of_A2 A2 h2 hc2 ha2 j (by rw [hT2]; exact ht0)
  refine ⟨L1, L2, hL1, hL2, le_of_tendsto_of_tendsto hL2 hL1 ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (prop16_model habar hγ1 A2 M1 M2 h1 h2 hc1 hc2 t0 ht0 hord).1 j a ha

/-- **Theorem 17 (equilibria cannot separate in an ordered way), for the model.** With `a̲ = 0`,
`γ ≤ 1` and Assumption 2, let `g₁` and `g₂` be equilibrium rate paths in the sense of Definition 1
with bond supply `B > 0` that coincide (almost everywhere) on `[0, t₀)` and satisfy
`R²(t₀, t) ≥ R¹(t₀, t)` for all `t ∈ [t₀, T]`. Then `g₁ = g₂`. The paper's `t₀` is the last date
up to which the paths coincide; any coincidence date with the ordering works. -/
theorem theorem17_model (M : Model) (habar : M.abar = 0) (hγ1 : M.γ ≤ 1)
    (A2 : Assumption2 M.toPrimitives)
    {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B)
    {g1 g2 : LinftyW (lebesgueOn M.T)} (h1 : M.IsEquilibrium ν B g1)
    (h2 : M.IsEquilibrium ν B g2) {t0 : ℝ} (ht0 : t0 ∈ Icc 0 M.T)
    (hco : ∀ᵐ t ∂volume, t ∈ Ico 0 t0 →
      ofW (lebesgueOn M.T) g1 t = ofW (lebesgueOn M.T) g2 t)
    (hord : ∀ s ∈ Icc t0 M.T, ∫ u in t0..s, ofW (lebesgueOn M.T) g1 u ≤
      ∫ u in t0..s, ofW (lebesgueOn M.T) g2 u) : g1 = g2 :=
  theorem17_of_prop16 M habar hγ1 A2 (prop16_model habar hγ1 A2) hsupp hB h1 h2 ht0 hco hord

end Model

end MFG.Household
