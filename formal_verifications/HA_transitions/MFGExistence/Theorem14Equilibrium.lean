import MFGExistence.Theorem14Model
import MFGExistence.OverhangModel

/-!
# Lemma 13 and Theorem 14 for the equilibria of Definition 1

`lemma13` and `theorem14_model` (in `Theorem14Model.lean`) concern plans that are optimal in the
infinite-horizon problem. An equilibrium in the sense of Definition 1 (`IsEquilibrium`) is defined
by the paper's finite-horizon objective `J_r`. Lemma 19 (ii) links the two: every maximizer of
`J_r` agrees almost everywhere on `[0, T]` with the infinite-horizon optimal plan, so the two have
the same aggregate wealth on `[0, T]` and the same aggregate consumption at almost every date of
`[0, T]` (`exists_optI_of_Jr`).

* `lemma13_Jr`, `theorem14_Jr`: Lemma 13 and Theorem 14 for maximizers of `J_r`.
* `lemma13_equilibrium`: **Lemma 13** as stated in the paper: in every equilibrium, the rate path
  and aggregate consumption have versions continuous on `[0, T]`.
* `theorem14_equilibrium`: **Theorem 14** as stated in the paper: with `a̲ = 0` and intertemporal
  gross substitutes, there is at most one equilibrium.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology MFG.Band
open scoped ENNReal

namespace Model

variable {M : Model} {ν : Measure IState} {c : ℝ → IState × Path → ℝ}

/-- The aggregate income `Y` of Lemma 13 is the aggregate income of Theorem 4 (`aggY`). -/
lemma l13_aggY_eq_aggY (ν : Measure IState) : M.l13_aggY ν = M.aggY ν := rfl

/-- Plans equal almost everywhere on `[0, T]` have the same aggregate consumption at almost every
date of `[0, T]`. -/
lemma aggC_congr_T [IsProbabilityMeasure ν] {c c' : ℝ → IState × Path → ℝ}
    (h : ∀ᵐ q ∂(M.pmeasT ν), c q.1 q.2 = c' q.1 q.2) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → M.aggC ν c t = M.aggC ν c' t := by
  unfold pmeasT at h
  have h1 := Measure.ae_ae_of_ae_prod h
  rw [ae_restrict_iff' measurableSet_Icc] at h1
  filter_upwards [h1] with t ht htI
  unfold aggC
  exact integral_congr_ae (ht htI)

/-- **From `J_r` to the infinite-horizon problem.** For a maximizer `c` of `J_r`, the
infinite-horizon optimal plan `d` of Lemma 19 (ii) has the aggregate wealth of `c` at every date of
`[0, T]` and its aggregate consumption at almost every date of `[0, T]`. -/
lemma exists_optI_of_Jr (htail : M.Tail) [IsProbabilityMeasure ν] {A0 : ℝ} (hsupp : M.Supp ν A0)
    (hc : IsPPlan c) (hf : M.PFeas ν c) (hopt : M.Jr ν c = M.Vr ν) :
    ∃ d, IsPPlan d ∧ M.PFeasI ν d ∧ M.JI ν d ≠ ⊥ ∧ M.JI ν d = M.VI ν ∧
      (∀ t ∈ Icc 0 M.T, M.aggW ν d t = M.aggW ν c t) ∧
      (∀ᵐ t ∂volume, t ∈ Icc 0 M.T → M.aggC ν d t = M.aggC ν c t) := by
  obtain ⟨d, hdP, hdF, hdV, -, -, -, -, hu, -⟩ := M.lemma19_ii htail hsupp
  have he := hu c hc hf hopt
  refine ⟨d, hdP, hdF, by rw [hdV]; exact M.VI_ne_bot hsupp, hdV, fun t ht => ?_, ?_⟩
  · exact (aggW_congr hc hdP he ht).symm
  · filter_upwards [aggC_congr_T he] with t h ht
    exact (h ht).symm

/-- **Lemma 13 for maximizers of `J_r`.** With `a̲ = 0`, if a maximizer of the paper's
finite-horizon objective `J_r` clears the bond market at every date of `[0, T]`, the rate path and
aggregate consumption have versions continuous on `[0, T]`, and these versions clear the market at
every date of `[0, T]`. -/
theorem lemma13_Jr (habar : M.abar = 0) (htail : M.Tail) [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (hc : IsPPlan c) (hf : M.PFeas ν c) (hopt : M.Jr ν c = M.Vr ν)
    {B : ℝ} (hB : 0 < B) (hclear : ∀ t ∈ Icc 0 M.T, M.aggW ν c t = B) :
    ∃ rt C : ℝ → ℝ, ContinuousOn rt (Icc 0 M.T) ∧ ContinuousOn C (Icc 0 M.T) ∧
      (∀ᵐ t ∂volume, t ∈ Icc 0 M.T → rt t = M.r t) ∧
      (∀ᵐ t ∂volume, t ∈ Icc 0 M.T → C t = M.aggC ν c t) ∧
      ∀ t ∈ Icc 0 M.T, C t = M.l13_aggY ν t + rt t * B := by
  obtain ⟨d, hdP, hdF, hdB, hdV, hW, hC⟩ := exists_optI_of_Jr htail hsupp hc hf hopt
  obtain ⟨rt, C, hrc, hCc, hr, hCd, hCY⟩ :=
    lemma13 habar htail hsupp hdP hdF hdB hdV hB fun t ht => by rw [hW t ht]; exact hclear t ht
  refine ⟨rt, C, hrc, hCc, hr, ?_, hCY⟩
  filter_upwards [hCd, hC] with t h1 h2 ht
  rw [h1 ht, h2 ht]

/-- **Theorem 14 for maximizers of `J_r`.** With `a̲ = 0` and intertemporal gross substitutes, two
models with the same primitives, tail `r∞` after `T` and the same initial law, whose maximizers of
`J_r` clear the bond market at every date of `[0, T]` with supply `B > 0`, have the same rate path
almost everywhere on `[0, T]`. -/
theorem theorem14_Jr {P : Primitives} (habar : P.abar = 0) [IsProbabilityMeasure ν] {A0 : ℝ}
    (igs : IGSModel P ν) {M1 M2 : Model} (h1 : M1.toPrimitives = P) (h2 : M2.toPrimitives = P)
    (ht1 : M1.Tail) (ht2 : M2.Tail) (hsupp : M1.Supp ν A0) {c1 c2 : ℝ → IState × Path → ℝ}
    (hc1 : IsPPlan c1) (hf1 : M1.PFeas ν c1) (ho1 : M1.Jr ν c1 = M1.Vr ν)
    (hc2 : IsPPlan c2) (hf2 : M2.PFeas ν c2) (ho2 : M2.Jr ν c2 = M2.Vr ν)
    {B : ℝ} (hB : 0 < B) (hcl1 : ∀ t ∈ Icc 0 P.T, M1.aggW ν c1 t = B)
    (hcl2 : ∀ t ∈ Icc 0 P.T, M2.aggW ν c2 t = B) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 P.T → M1.r t = M2.r t := by
  have hsupp2 : M2.Supp ν A0 := st_Supp_congr (h1.trans h2.symm) hsupp
  obtain ⟨d1, hd1P, hd1F, hd1B, hd1V, hW1, -⟩ := exists_optI_of_Jr ht1 hsupp hc1 hf1 ho1
  obtain ⟨d2, hd2P, hd2F, hd2B, hd2V, hW2, -⟩ := exists_optI_of_Jr ht2 hsupp2 hc2 hf2 ho2
  have hT1 : M1.T = P.T := by rw [show M1.T = M1.toPrimitives.T from rfl, h1]
  have hT2 : M2.T = P.T := by rw [show M2.T = M2.toPrimitives.T from rfl, h2]
  refine theorem14_model habar igs h1 h2 ht1 ht2 hsupp hd1P hd1F hd1B hd1V hd2P hd2F hd2B hd2V hB
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [hW1 t (by rw [hT1]; exact ht)]; exact hcl1 t ht
  · rw [hW2 t (by rw [hT2]; exact ht)]; exact hcl2 t ht

/-- **Lemma 13 (equilibrium rates are continuous).** With `a̲ = 0`, in every equilibrium in the
sense of Definition 1 with bond supply `B > 0`, the rate path has a version `r̃` continuous on
`[0, T]`, and for every optimal plan aggregate consumption has a version `C̃` continuous on
`[0, T]`, with `C̃(t) = Y(t) + r̃(t) B` at every date of `[0, T]`. -/
theorem lemma13_equilibrium (M : Model) (habar : M.abar = 0) [IsProbabilityMeasure ν]
    {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B) {g : LinftyW (lebesgueOn M.T)}
    (heq : M.IsEquilibrium ν B g) :
    ∃ rt : ℝ → ℝ, ContinuousOn rt (Icc 0 M.T) ∧
      (∀ᵐ t ∂(lebesgueOn M.T), rt t = ofW (lebesgueOn M.T) g t) ∧
      ∀ c, IsPPlan c → (M.rateModel g).PFeas ν c →
        (M.rateModel g).Jr ν c = (M.rateModel g).Vr ν →
        ∃ C : ℝ → ℝ, ContinuousOn C (Icc 0 M.T) ∧
          (∀ᵐ t ∂(lebesgueOn M.T), C t = (M.rateModel g).aggC ν c t) ∧
          ∀ t ∈ Icc 0 M.T, C t = M.l13_aggY ν t + rt t * B := by
  obtain ⟨hr, c0, hc0, hf0, -, ho0, hcl0⟩ := heq
  have hNt := rateModel_tail (M := M) g
  have hNs : (M.rateModel g).Supp ν A0 := hsupp
  have habarN : (M.rateModel g).abar = 0 := habar
  obtain ⟨rt, -, hrc, -, hrt, -, -⟩ := lemma13_Jr habarN hNt hNs hc0 hf0 ho0 hB hcl0
  refine ⟨rt, hrc, ?_, fun c hc hf ho => ?_⟩
  · filter_upwards [ae_restrict_of_ae hrt, ae_restrict_mem measurableSet_Icc, hr] with t h1 h2 h3
    exact (h1 h2).trans h3
  · -- `c` and `c0` agree almost everywhere on `[0, T]`, so `c` clears the market too
    obtain ⟨d, hdP, -, -, -, -, -, -, hu, -⟩ := (M.rateModel g).lemma19_ii hNt hNs
    have hcl : ∀ t ∈ Icc 0 M.T, (M.rateModel g).aggW ν c t = B := fun t ht => by
      rw [aggW_congr hc hdP (hu c hc hf ho) ht, ← aggW_congr hc0 hdP (hu c0 hc0 hf0 ho0) ht]
      exact hcl0 t ht
    obtain ⟨rt', C, hrc', hCc, hrt', hC, hCY⟩ := lemma13_Jr habarN hNt hNs hc hf ho hB hcl
    have hrr : ∀ t ∈ Icc 0 M.T, rt' t = rt t := l13_eqOn_of_ae_eq M.hT hrc' hrc (by
      filter_upwards [hrt', hrt] with t h1 h2 ht
      rw [h1 ht, h2 ht])
    refine ⟨C, hCc, ?_, fun t ht => ?_⟩
    · filter_upwards [ae_restrict_of_ae hC, ae_restrict_mem measurableSet_Icc] with t h1 h2
      exact h1 h2
    · rw [hCY t ht, hrr t ht, l13_aggY_congrP (rateModel_prim g) ν t]

/-- **Theorem 14 (uniqueness).** With `a̲ = 0`, if aggregate consumption satisfies intertemporal
gross substitutes (`IGSModel`), there is at most one equilibrium in the sense of Definition 1 with
bond supply `B > 0`. -/
theorem theorem14_equilibrium (M : Model) (habar : M.abar = 0) [IsProbabilityMeasure ν]
    {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B) (igs : IGSModel M.toPrimitives ν)
    {g1 g2 : LinftyW (lebesgueOn M.T)} (h1 : M.IsEquilibrium ν B g1)
    (h2 : M.IsEquilibrium ν B g2) : g1 = g2 := by
  obtain ⟨hr1, c1, hc1, hf1, -, ho1, hcl1⟩ := h1
  obtain ⟨hr2, c2, hc2, hf2, -, ho2, hcl2⟩ := h2
  have h := theorem14_Jr (P := M.toPrimitives) (M1 := M.rateModel g1) (M2 := M.rateModel g2)
    habar igs rfl rfl (rateModel_tail g1) (rateModel_tail g2) hsupp hc1 hf1 ho1 hc2 hf2 ho2 hB
    hcl1 hcl2
  apply (ofW (lebesgueOn M.T)).injective
  apply Lp.ext
  filter_upwards [hr1, hr2, ae_restrict_of_ae h, ae_restrict_mem measurableSet_Icc]
    with t e1 e2 e3 ht
  rw [← e1, ← e2]
  exact e3 ht

end Model

end MFG.Household
