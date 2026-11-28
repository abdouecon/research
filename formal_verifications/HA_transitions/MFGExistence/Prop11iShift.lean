import MFGExistence.LinkT
import MFGExistence.Prop11iConcave

/-!
# Proposition 11 (i): the household problem from a state has an optimal plan

The proof of Proposition 11 (i) takes "the household's optimal plan from `(a, j, t)`". The
appendix applies the results of Appendix B household by household; here this is done by viewing
the problem of a household that starts from the state `(a, j)` at the date `t < T` as the problem
of a population with the Dirac initial law at `(a, j)` in the model shifted by `t`:

* `shiftM t`: the model with horizon `T - t` and rate path `s ↦ r(t + s)` up to `T - t`, then
  `r∞` (so that it satisfies `Tail` whatever `r` does after `T`); its cumulative return from
  date zero is the cumulative return `R(t, t + σ)` of the original model on `[0, T - t]`
  (`shiftM_Dt0`);
* the bridge: for the Dirac law at `x = (a, j)`, the objective `J_r` of the shifted model equals
  the objective of the household problem from `(a, j, t)` (`Jr_dirac`), feasibility on
  `[0, T - t]` is feasibility of the household problem (`pfeas_dirac`), and the two values are
  equal (`Vr_dirac`);
* `exists_opt_state`: Lemma 19 (ii) for the shifted model gives an optimal plan of the household
  problem from `(a, j, t)`, the section of the optimal plan of the shifted problem on `[0, ∞)`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- Wealth at `σ` depends on the cumulative return only on `[0, σ]`. -/
lemma wealth_congr_D (y : Bool → ℝ) {D D' : ℝ → ℝ} (a : ℝ) (j : Bool) (c : ℝ → Path → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (hD : ∀ τ ∈ Icc 0 σ, D τ = D' τ) (ω : Path) :
    wealth y D a j c σ ω = wealth y D' a j c σ ω := by
  unfold wealth
  rw [hD σ ⟨hσ, le_rfl⟩]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le hσ] at hτ
  simp only [hD τ hτ]

namespace Model

variable (M : Model)

/-! ## The shifted model -/

/-- The primitives with the horizon `T - t`. -/
def shiftP (t : ℝ) (ht : t < M.T) : Primitives :=
  { M.toPrimitives with T := M.T - t, hT := sub_pos.mpr ht }

/-- **The model of the household problem from date `t`:** horizon `T - t`, and the rate path
`s ↦ r(t + s)` up to `T - t`, followed by `r∞`. -/
noncomputable def shiftM (t : ℝ) (ht : t < M.T) : Model where
  toPrimitives := M.shiftP t ht
  r := fun s => if s ≤ M.T - t then M.r (t + s) else M.rinf
  hr_meas := Measurable.ite (measurableSet_le measurable_id measurable_const)
    (M.measurable_r_shift t) measurable_const
  hr_lo := fun s => by
    change M.rlo ≤ if s ≤ M.T - t then M.r (t + s) else M.rinf
    split_ifs
    · exact M.hr_lo _
    · exact M.hlo
  hr_hi := fun s => by
    change (if s ≤ M.T - t then M.r (t + s) else M.rinf) ≤ M.rhi
    split_ifs
    · exact M.hr_hi _
    · exact M.hhi

variable {M}

lemma shiftM_T {t : ℝ} (ht : t < M.T) : (M.shiftM t ht).T = M.T - t := rfl

lemma shiftM_tail {t : ℝ} (ht : t < M.T) : (M.shiftM t ht).Tail := by
  intro s hs
  change (if s ≤ M.T - t then M.r (t + s) else M.rinf) = M.rinf
  split_ifs with h
  · exact absurd h (not_le.mpr hs)
  · rfl

/-- The cumulative return of the shifted model from date zero is `R(t, t + σ)` on `[0, T - t]`. -/
lemma shiftM_Dt0 {t : ℝ} (ht : t < M.T) {σ : ℝ} (hσ : σ ∈ Icc 0 (M.T - t)) :
    (M.shiftM t ht).Dt 0 σ = M.Dt t σ := by
  rw [Dt_eq_integral, M.Dt_eq_integral]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hσ.1] at hs
  change (if 0 + s ≤ M.T - t then M.r (t + (0 + s)) else M.rinf) = M.r (t + s)
  rw [zero_add, ite_eq_left (le_trans hs.2 hσ.2)]

lemma shiftM_wealth {t : ℝ} (ht : t < M.T) {σ : ℝ} (hσ : σ ∈ Icc 0 (M.T - t)) (a : ℝ)
    (j : Bool) (c : ℝ → Path → ℝ) (ω : Path) :
    wealth M.y ((M.shiftM t ht).Dt 0) a j c σ ω = wealth M.y (M.Dt t) a j c σ ω :=
  wealth_congr_D M.y a j c hσ.1 (fun _ hτ => shiftM_Dt0 ht ⟨hτ.1, le_trans hτ.2 hσ.2⟩) ω

/-! ## A household with a given initial state -/

/-- The law of the households of a population concentrated at one initial state. -/
lemma popP_dirac (x : IState) : M.popP (Measure.dirac x) = (M.P x.2).map (Prod.mk x) := by
  ext s hs
  rw [popP, Measure.dirac_compProd_apply hs, Measure.map_apply measurable_prodMk_left hs,
    initKer_apply]

/-- The embedding of the dates and paths of one household into those of the population. -/
def embX (x : IState) : ℝ × Path → ℝ × (IState × Path) := Prod.map id (Prod.mk x)

lemma measurableEmbedding_embX (x : IState) : MeasurableEmbedding (embX x) :=
  MeasurableEmbedding.prodMap MeasurableEmbedding.id (measurableEmbedding_prodMk_left x)

lemma prod_dirac (μ : Measure ℝ) [SFinite μ] (x : IState) :
    μ.prod (M.popP (Measure.dirac x)) = (μ.prod (M.P x.2)).map (embX x) := by
  rw [popP_dirac]
  unfold embX
  rw [← Measure.map_prod_map μ (M.P x.2) measurable_id measurable_prodMk_left, Measure.map_id]

/-- The population plan of a household plan, ignoring the initial state. -/
def liftP (c : ℝ → Path → ℝ) : ℝ → IState × Path → ℝ := fun σ p => c σ p.2

lemma isPPlan_liftP {c : ℝ → Path → ℝ} (hc : IsPlan c) : IsPPlan (liftP c) :=
  ⟨hc.meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
    fun σ p => hc.nonneg σ p.2, fun σ hσ _ ω ω' hn hn' hs => hc.adapted σ hσ ω ω' hn hn' hs⟩

lemma sec_liftP (c : ℝ → Path → ℝ) (x : IState) : sec (liftP c) x = c := rfl

/-! ## The bridge between the two formulations -/

section Bridge

variable {t : ℝ} (ht : t < M.T) (a : ℝ) (j : Bool)

/-- Feasibility of the shifted population at `(a, j)` is feasibility of the household problem
from `(a, j, t)`. -/
lemma pfeas_dirac (c : ℝ → IState × Path → ℝ) :
    (M.shiftM t ht).PFeas (Measure.dirac (a, j)) c ↔ M.Feasible t a j (sec c (a, j)) := by
  unfold PFeas Feasible FeasibleOn
  rw [show (M.shiftM t ht).popP (Measure.dirac (a, j)) = (M.P j).map (Prod.mk (a, j)) from
    popP_dirac (M := M.shiftM t ht) (a, j),
    (measurableEmbedding_prodMk_left (a, j)).ae_map_iff]
  refine Filter.eventually_congr (ae_of_all _ fun ω => ?_)
  refine and_congr Iff.rfl (forall₂_congr fun σ hσ => ?_)
  change M.abar ≤ wealth M.y ((M.shiftM t ht).Dt 0) a j (sec c (a, j)) σ ω ↔
    M.abar ≤ wealth M.y (M.Dt t) a j (sec c (a, j)) σ ω
  rw [shiftM_wealth ht hσ]

/-- The terminal value of the shifted population at `(a, j)` is the terminal value of the
household problem from `(a, j, t)`. -/
lemma pterm_dirac (c : ℝ → IState × Path → ℝ) :
    (M.shiftM t ht).pterm c ∘ Prod.mk (a, j) = M.term t a j (sec c (a, j)) := by
  funext ω
  change M.termF (state j (M.T - t) ω) (wealth M.y ((M.shiftM t ht).Dt 0) a j (sec c (a, j))
      (M.T - t) ω) = M.term t a j (sec c (a, j)) ω
  rw [shiftM_wealth ht ⟨sub_nonneg.mpr ht.le, le_rfl⟩]
  rfl

lemma pmeasT_dirac :
    (M.shiftM t ht).pmeasT (Measure.dirac (a, j)) = (M.meas j (M.T - t)).map (embX (a, j)) := by
  unfold pmeasT meas
  exact prod_dirac (M := M.shiftM t ht) _ (a, j)

/-- **The bridge.** For the Dirac law at `(a, j)`, the objective `J_r` of the shifted model is the
objective of the household problem from `(a, j, t)`. -/
theorem Jr_dirac (c : ℝ → IState × Path → ℝ) :
    (M.shiftM t ht).Jr (Measure.dirac (a, j)) c = M.obj t a j (sec c (a, j)) := by
  classical
  have hE := measurableEmbedding_embX (a, j)
  have hpm := pmeasT_dirac ht a j
  have hpp : (M.shiftM t ht).popP (Measure.dirac (a, j)) = (M.P j).map (Prod.mk (a, j)) :=
    popP_dirac (M := M.shiftM t ht) (a, j)
  have hrun : (M.shiftM t ht).prun c ∘ embX (a, j) = M.run (sec c (a, j)) := rfl
  have h1 : (M.shiftM t ht).PPos ((M.shiftM t ht).pmeasT (Measure.dirac (a, j))) c ↔
      M.PosCons (M.meas j (M.T - t)) (sec c (a, j)) := by
    unfold PPos Primitives.PosCons
    rw [hpm, hE.ae_map_iff]
    rfl
  have h2 : Integrable ((M.shiftM t ht).prun c) ((M.shiftM t ht).pmeasT (Measure.dirac (a, j))) ↔
      Integrable (M.run (sec c (a, j))) (M.meas j (M.T - t)) := by
    rw [hpm, hE.integrable_map_iff, hrun]
  have h3 : Integrable ((M.shiftM t ht).pterm c) ((M.shiftM t ht).popP (Measure.dirac (a, j))) ↔
      Integrable (M.term t a j (sec c (a, j))) (M.P j) := by
    rw [hpp, (measurableEmbedding_prodMk_left (a, j)).integrable_map_iff, pterm_dirac ht]
  have e1 : ∫ q, (M.shiftM t ht).prun c q ∂((M.shiftM t ht).pmeasT (Measure.dirac (a, j))) =
      ∫ p, M.run (sec c (a, j)) p ∂(M.meas j (M.T - t)) := by
    rw [hpm, hE.integral_map]; rfl
  have e2 : ∫ p, (M.shiftM t ht).pterm c p ∂((M.shiftM t ht).popP (Measure.dirac (a, j))) =
      ∫ ω, M.term t a j (sec c (a, j)) ω ∂(M.P j) := by
    rw [hpp, (measurableEmbedding_prodMk_left (a, j)).integral_map, ← pterm_dirac ht]; rfl
  unfold Jr obj
  by_cases hc : M.PosCons (M.meas j (M.T - t)) (sec c (a, j)) ∧
      Integrable (M.run (sec c (a, j))) (M.meas j (M.T - t)) ∧
      Integrable (M.term t a j (sec c (a, j))) (M.P j)
  · rw [ite_eq_left hc, ite_eq_left ⟨h1.mpr hc.1, h2.mpr hc.2.1, h3.mpr hc.2.2⟩, e1, e2]
    rfl
  · have hc' : ¬((M.shiftM t ht).PPos ((M.shiftM t ht).pmeasT (Measure.dirac (a, j))) c ∧
        Integrable ((M.shiftM t ht).prun c) ((M.shiftM t ht).pmeasT (Measure.dirac (a, j))) ∧
        Integrable ((M.shiftM t ht).pterm c) ((M.shiftM t ht).popP (Measure.dirac (a, j)))) := by
      rintro ⟨q1, q2, q3⟩
      exact hc ⟨h1.mp q1, h2.mp q2, h3.mp q3⟩
    rw [ite_eq_right hc, ite_eq_right hc']

/-- The value of the shifted population at `(a, j)` is the value of the household problem from
`(a, j, t)`. -/
theorem Vr_dirac : (M.shiftM t ht).Vr (Measure.dirac (a, j)) = M.v j a t := by
  apply le_antisymm
  · refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
    rw [Jr_dirac ht a j c]
    exact M.obj_le_v (hc.isPlan_sec (a, j)) ((pfeas_dirac ht a j c).mp hf)
  · refine iSup₂_le fun c ⟨hc, hf⟩ => ?_
    have hP := isPPlan_liftP hc
    have hF : (M.shiftM t ht).PFeas (Measure.dirac (a, j)) (liftP c) :=
      (pfeas_dirac ht a j (liftP c)).mpr hf
    have := (M.shiftM t ht).Jr_le_Vr hP hF
    rwa [Jr_dirac ht a j (liftP c), sec_liftP] at this

end Bridge

/-! ## An optimal plan from a state -/

/-- **An optimal plan from a state.** For a date `t ∈ [0, T)` and a state `(a, j)` with `a ≥ a̲`,
the household problem from `(a, j, t)` has an optimal plan: the section at `(a, j)` of the
optimal plan of the shifted problem on `[0, ∞)` (Lemma 19 (ii) for the shifted model). -/
theorem exists_opt_state {t a : ℝ} (ht : t < M.T) (ha : M.abar ≤ a) (j : Bool) :
    ∃ c : ℝ → IState × Path → ℝ, IsPPlan c ∧
      (M.shiftM t ht).PFeasI (Measure.dirac (a, j)) c ∧
      (M.shiftM t ht).JI (Measure.dirac (a, j)) c ≠ ⊥ ∧
      (M.shiftM t ht).JI (Measure.dirac (a, j)) c = (M.shiftM t ht).VI (Measure.dirac (a, j)) ∧
      M.Feasible t a j (sec c (a, j)) ∧ M.obj t a j (sec c (a, j)) = M.v j a t := by
  have hsupp : (M.shiftM t ht).Supp (Measure.dirac (a, j)) a := by
    unfold Supp
    rw [ae_dirac_eq]
    exact ⟨ha, le_rfl⟩
  obtain ⟨c, hcP, hcF, hcB, hcV⟩ := (M.shiftM t ht).exists_optI (shiftM_tail ht) hsupp
  obtain ⟨hF, -, hrV⟩ := (M.shiftM t ht).optr_of_optI (shiftM_tail ht) hsupp hcP hcF hcB hcV
  refine ⟨c, hcP, hcF, hcB, hcV, (pfeas_dirac ht a j c).mp hF, ?_⟩
  rw [← Jr_dirac ht a j c, hrV, Vr_dirac ht a j]

/-- **An optimal plan from a state**, in the formulation of the household problem. -/
theorem exists_optPlan_state {t a : ℝ} (ht : t < M.T) (ha : M.abar ≤ a) (j : Bool) :
    ∃ c : ℝ → Path → ℝ, IsPlan c ∧ M.Feasible t a j c ∧ M.obj t a j c = M.v j a t := by
  obtain ⟨c, hcP, -, -, -, hF, hO⟩ := exists_opt_state ht ha j
  exact ⟨sec c (a, j), hcP.isPlan_sec (a, j), hF, hO⟩

end Model

end MFG.Household
