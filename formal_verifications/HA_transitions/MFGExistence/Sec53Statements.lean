import MFGExistence.Lemma15Path

/-!
# The statements of Lemma 15 and Proposition 16 (Section 5.3), as propositions

`Lemma15Concl` and `Prop16Concl` state the conclusions of Lemma 15 and Proposition 16 of the paper
(v13) for the model. `Lemma15.lean` proves `Lemma15Stmt` from Assumption 2, `Prop16Model.lean`
proves `Prop16Stmt` from it, and `Theorem17Model.lean` uses `Prop16Stmt`.

Lemma 15 for a continuous rate path, a date `t ∈ [0, T)`, a state `(a, j)` with `a > 0` and an
optimal plan `c` from there:

* the response of consumption to the rate path: for every direction `h` that vanishes after some
  date `T' < T`, `ε ↦ c_j(a, t; r + ε h)` has derivative `∫_t^T h(s) G_t(s) ds / u''(c_j(a, t))`
  at `ε = 0`, with `u''(c) = -γ c^{-γ-1}`; this is the paper's
  `∂c_j(a, t)/∂r(s) = G_t(s)/u''(c_j(a, t))` for a rate change concentrated at `s`;
* `G_t(s) = E_t[e^{-∫_t^s ξ} N(s) 1{s < τ}]` (`Gker t a j c (s - t)`) is nonnegative and
  nonincreasing on `[t, T)`, and strictly decreasing on every `[s, s']` with
  `ℙ_t(τ > s') > 0`.

Proposition 16 for continuous rate paths `r¹` and `r²` with `R²(t₀, t) ≥ R¹(t₀, t)` on `[t₀, T]`:
`c_j(a, t₀; r²) ≤ c_j(a, t₀; r¹)` at every state with `a > 0`, strictly if in addition
`R²(t₀, t) > R¹(t₀, t)` at dates `t` arbitrarily close to `t₀`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

namespace Model

/-- **The conclusion of Lemma 15** for the model `M` at `(t, a, j)` with the plan `c`. -/
def Lemma15Concl (M : Model) (t a : ℝ) (j : Bool) (c : ℝ → Path → ℝ) : Prop :=
  (∀ h (hd : Direction M.T h), (∃ T' < M.T, ∀ s, T' ≤ s → h s = 0) →
    HasDerivAt (fun ε => (M.pert h hd.meas ε).cfun j a t)
      ((∫ s in t..M.T, h s * M.Gker t a j c (s - t)) / (-M.γ * M.cfun j a t ^ (-M.γ - 1))) 0) ∧
  (∀ σ ∈ Ico 0 (M.T - t), 0 ≤ M.Gker t a j c σ) ∧
  AntitoneOn (M.Gker t a j c) (Ico 0 (M.T - t)) ∧
  ∀ σ σ', 0 ≤ σ → σ < σ' → σ' < M.T - t → 0 < M.P j {ω | M.Alive t a j c σ' ω} →
    M.Gker t a j c σ' < M.Gker t a j c σ

/-- **Lemma 15**, as a proposition about the economy `P`: its conclusion holds for every continuous
rate path, every date of `[0, T)`, every state above the limit and every optimal plan. -/
def Lemma15Stmt (P : Primitives) : Prop :=
  ∀ M : Model, M.toPrimitives.SameEcon P → M.ContPath → ∀ t ∈ Ico 0 M.T, ∀ a, 0 < a → ∀ j c,
    IsPlan c → M.Feasible t a j c → M.obj t a j c = M.v j a t → M.Lemma15Concl t a j c

/-- **The conclusion of Proposition 16** for two models and a date `t₀`. -/
def Prop16Concl (M1 M2 : Model) (t0 : ℝ) : Prop :=
  (∀ j a, 0 < a → M2.cfun j a t0 ≤ M1.cfun j a t0) ∧
  ((∀ η > 0, ∃ s ∈ Ioo t0 (t0 + η), ∫ u in t0..s, M1.r u < ∫ u in t0..s, M2.r u) →
    ∀ j a, 0 < a → M2.cfun j a t0 < M1.cfun j a t0)

/-- **Proposition 16**, as a proposition about the economy `P`: for continuous rate paths with
`R²(t₀, t) ≥ R¹(t₀, t)` on `[t₀, T]`, its conclusion holds. -/
def Prop16Stmt (P : Primitives) : Prop :=
  ∀ M1 M2 : Model, M1.toPrimitives.SameEcon P → M2.toPrimitives.SameEcon P →
    M1.ContPath → M2.ContPath → ∀ t0 ∈ Ico 0 P.T,
      (∀ s ∈ Icc t0 P.T, ∫ u in t0..s, M1.r u ≤ ∫ u in t0..s, M2.r u) → Prop16Concl M1 M2 t0

end Model

end MFG.Household
