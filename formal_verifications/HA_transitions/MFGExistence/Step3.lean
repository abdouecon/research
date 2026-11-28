import MFGExistence.DPPLower

/-!
# Step 3 of the proof of Lemma 25 (dynamic programming)

Both statements of Step 3: (18) for every plan that keeps wealth above the limit on `[t, t + h]`
(`dpp_lower`), and (18) with the reverse inequality for every feasible plan with a finite payoff
(`dpp_upper`); for the optimal plan the two give the equality of the paper. Both rest on the
Markov property of income at a fixed date (`Primitives.markov`).
-/

namespace MFG.Household

namespace Model

variable (M : Model)

/-- **Step 3 of the proof of Lemma 25 (dynamic programming).** -/
theorem step3 : M.Step3 :=
  ⟨fun _ _ _ _ _ ht hh hth ha hc hf hpos hint => M.dpp_lower ht hh hth ha hc hf hpos hint,
    fun _ _ _ _ _ ht hh hth hc hf hobj => M.dpp_upper ht hh hth hc hf hobj⟩

end Model

end MFG.Household
