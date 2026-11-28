import MFGExistence.Step3

/-!
# Lemma 25 and Proposition 11(ii)

All five steps of the proof of Lemma 25 are proved: Steps 1 and 2 (`step1`, `step2`), Step 3,
the dynamic programming principle (18) in both directions (`step3`, from the Markov property of
income), Step 4 (`step4`, from Steps 1 to 3 rather than from Lemma 21), and Step 5 (`step5`, with
nearly optimal plans rather than Lemmas 19 and 20).
-/

namespace MFG.Household

open MeasureTheory Set Real

namespace Model

variable (M : Model)

/-- **Lemma 25 (the value function).** The value function of the household problem is finite and
continuous on `[a̲, ∞) × [0, T]`, grows less than linearly in wealth, satisfies `v(·, T) = v∞`,
and at date zero prices is a constrained viscosity solution of (17) in the sense of
Definition 22 that belongs to the growth class `𝒢`. -/
theorem lemma25 :
    (∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T → M.v j a t ≠ ⊥ ∧ M.v j a t ≠ ⊤) ∧
    (∀ j, ContinuousOn (fun p : ℝ × ℝ => (M.v j p.1 p.2).toReal)
      {p | M.abar ≤ p.1 ∧ p.2 ∈ Icc 0 M.T}) ∧
    (∃ C ϑ : ℝ, 0 ≤ C ∧ 0 ≤ ϑ ∧ ϑ < 1 ∧ ∀ j a t, M.abar ≤ a → t ∈ Icc 0 M.T →
      |(M.v j a t).toReal| ≤ C * (1 + (a - M.abar) ^ ϑ)) ∧
    (∀ j a, M.abar ≤ a → M.v j a M.T = (((M.vinf j a).toReal : ℝ) : EReal)) ∧
    M.setup.IsSub M.W ∧ M.setup.IsSuper M.W ∧ M.setup.Growth M.W :=
  M.lemma25_of_step34 M.step3 (M.step4 M.step3)

/-- **Proposition 11(ii).** The value function is the unique constrained viscosity solution of
(12) with the state constraint (15) and the terminal condition (17) that grows less than linearly
in wealth: at date zero prices, every subsolution and supersolution in `𝒢` with terminal value
`v∞` equals `W` on `𝒬`. -/
theorem proposition11_ii
    {V : Bool → ℝ × ℝ → ℝ} (hV : M.setup.IsSub V ∧ M.setup.IsSuper V) (gV : M.setup.Growth V)
    (hT : ∀ j x, (x, M.T) ∈ M.setup.Q → V j (x, M.T) = (M.vinf j (exp (M.R M.T) * x)).toReal) :
    ∀ j, ∀ p ∈ M.setup.Q, V j p = M.W j p :=
  M.proposition11_ii_of_step34 M.step3 (M.step4 M.step3) hV gV hT

end Model

end MFG.Household
