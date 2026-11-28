import MFGExistence.Stability
import MFGExistence.Aggregate
import MFGExistence.BandCompact
import MFGExistence.FixedPoint

/-!
# Theorem 4 for the model

This file defines the paper's map `Φ` of (4) on `L∞(0, T)` for the household model and proves the
two inputs of Theorem 4 that concern the model:

* **Lemma 21 for `Φ`** (`lemma21_PhiMap`): `Φ` is continuous on the band `𝒦(r̲, r̄)` for the weak
  star topology. The band embeds in a closed ball of the weak star dual of `L¹(0, T)`, which is
  compact (Banach–Alaoglu) and metrizable because `L¹(0, T)` is separable (Mathlib's
  `WeakDual.metrizable_of_isCompact`), so sequential continuity suffices. If `r_n → r` weakly star
  in the band, then `R_n(t) → R(t)` at every date (test with `1_{(0, t]}`), and Lemma 21
  (`MFGExistence/Stability.lean`) gives `m_{r_n} → m_r` and `M_{r_n} → M_r` uniformly on `[0, T]`
  and `C_{r_n} → C_r` weakly on `[0, T]`, so `Φ(r_n) → Φ(r)` weakly star (`t4_tendsto`).
* **Lemma 18 for the model** (`lawOfMotion`, `lemma18_model_iff`): aggregate wealth follows
  `M_r(t) = B + ∫₀ᵗ (Y + r M_r - C_r)` on `[0, T]`, so `Φ(r) = r` if and only if the optimal plan
  clears the bond market at every date of `[0, T]` (`lemma18_fixed_point_clears`, Gronwall, and
  `lemma18_clearing_fixed_point`).

`theorem4_model` is Theorem 4 for the model: if `Φ` maps the band into itself, an equilibrium
(Definition 1, `IsEquilibrium`) exists whose rate path lies in the band. With the invariance of the
band proved in `MFGExistence/Aggregate.lean`, `theorem5_model`, `theorem8_model` and
`corollary9_model` are the existence statements of Theorems 5 and 8 and Corollary 9.

A rate path `g ∈ L∞(0, T)` defines the model `M.rateModel g`: its representative, clipped to
`[r̲, r̄]` on `[0, T]` (which changes it only on a null set when `g` is in the band), extended by
`r∞` outside `[0, T]`. The plan `optPlan` is an optimal plan of the problem on `[0, ∞)`
(Lemma 19 (ii)), which is optimal for `J_r` (`optr_of_optI`). Aggregate income `Y(t) = E y(t)`
(`aggY`) does not depend on the rate path.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology MFG.Band
open scoped ENNReal

namespace Model

/-! ## The model of a rate path in the band -/

section RateModel

variable (M : Model)

/-- The rate path of `f`: `f` clipped to `[r̲, r̄]` on `[0, T]`, and `r∞` elsewhere. -/
noncomputable def t4rate (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Icc 0 M.T then max M.rlo (min M.rhi (f t)) else M.rinf

lemma t4rate_lo (f : ℝ → ℝ) (t : ℝ) : M.rlo ≤ M.t4rate f t := by
  unfold t4rate
  split_ifs
  · exact le_max_left _ _
  · exact M.hlo

lemma t4rate_hi (f : ℝ → ℝ) (t : ℝ) : M.t4rate f t ≤ M.rhi := by
  unfold t4rate
  split_ifs
  · exact max_le (le_trans M.hlo M.hhi) (min_le_left _ _)
  · exact M.hhi

lemma measurable_t4rate {f : ℝ → ℝ} (hf : Measurable f) : Measurable (M.t4rate f) :=
  Measurable.ite measurableSet_Icc (measurable_const.max (measurable_const.min hf))
    measurable_const

/-- The model with the primitives of `M` and the rate path `t4rate f`. -/
noncomputable def withRate (f : ℝ → ℝ) (hf : Measurable f) : Model where
  toPrimitives := M.toPrimitives
  r := M.t4rate f
  hr_meas := M.measurable_t4rate hf
  hr_lo := M.t4rate_lo f
  hr_hi := M.t4rate_hi f

/-- **The model of a rate path `r ∈ L∞(0, T)`**: the primitives of `M`, and the representative of
`r` clipped to `[r̲, r̄]` on `[0, T]` and extended by `r∞` outside `[0, T]`. -/
noncomputable def rateModel (g : LinftyW (lebesgueOn M.T)) : Model :=
  M.withRate (ofW (lebesgueOn M.T) g) (Lp.stronglyMeasurable _).measurable

variable {M}

lemma rateModel_prim (g : LinftyW (lebesgueOn M.T)) :
    (M.rateModel g).toPrimitives = M.toPrimitives := rfl

lemma rateModel_r (g : LinftyW (lebesgueOn M.T)) :
    (M.rateModel g).r = M.t4rate (ofW (lebesgueOn M.T) g) := rfl

/-- The model of a rate path has the tail `r∞` after `T`. -/
lemma rateModel_tail (g : LinftyW (lebesgueOn M.T)) : (M.rateModel g).Tail := by
  intro s hs
  have hsI : s ∉ Icc 0 M.T := fun h => absurd h.2 (not_le.mpr hs)
  rw [rateModel_r]
  unfold t4rate
  simp only [hsI, ↓reduceIte]
  rfl

/-- On `[0, T]`, the rate path of the model of `g` in the band is `g`, almost everywhere. -/
lemma rateModel_r_ae {g : LinftyW (lebesgueOn M.T)}
    (hg : g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi) :
    ∀ᵐ t ∂volume, t ∈ Icc 0 M.T → (M.rateModel g).r t = ofW (lebesgueOn M.T) g t := by
  have h := (ae_restrict_iff' measurableSet_Icc).mp hg
  filter_upwards [h] with t ht htI
  obtain ⟨h1, h2⟩ := ht htI
  rw [rateModel_r]
  unfold t4rate
  simp only [htI, ↓reduceIte]
  rw [min_eq_right h2, max_eq_right h1]

/-- The cumulative return of the model of `g` in the band is the pairing of `g` with the
indicator of `(0, t]`. -/
lemma rateModel_R {g : LinftyW (lebesgueOn M.T)} (hg : g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi)
    {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    (M.rateModel g).R t = pairingₗ (lebesgueOn M.T) g
      (indicatorConstLp 1 (measurableSet_Ioc (a := (0:ℝ)) (b := t)) (measure_ne_top _ _)
        (1:ℝ)) := by
  change _ = pairing (lebesgueOn M.T) (ofW (lebesgueOn M.T) g) _
  rw [pairing_indicator, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))]
  unfold R
  rw [intervalIntegral.integral_of_le ht.1]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [rateModel_r_ae hg] with s hs hsI
  exact hs ⟨hsI.1.le, le_trans hsI.2 ht.2⟩

end RateModel

/-! ## The map `Φ` -/

section Map

open Classical in
/-- An optimal plan of the problem on `[0, ∞)` (Lemma 19 (ii)), chosen once and for all; `0` if
there is none. -/
noncomputable def optPlan (M : Model) (ν : Measure IState) : ℝ → IState × Path → ℝ :=
  if h : ∃ c, IsPPlan c ∧ M.PFeasI ν c ∧ M.JI ν c ≠ ⊥ ∧ M.JI ν c = M.VI ν then h.choose
  else fun _ _ => 0

lemma optPlan_spec {M : Model} (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) :
    IsPPlan (M.optPlan ν) ∧ M.PFeasI ν (M.optPlan ν) ∧ M.JI ν (M.optPlan ν) ≠ ⊥ ∧
      M.JI ν (M.optPlan ν) = M.VI ν := by
  have h := M.exists_optI htail hsupp
  unfold optPlan
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- Aggregate income `Y(t) = E y(t)`, which does not depend on the rate path. -/
noncomputable def aggY (M : Model) (ν : Measure IState) (t : ℝ) : ℝ :=
  ∫ p, M.yPath p t ∂(M.popP ν)

/-- **The map (4)** at the rate path `g`, as a function of time:
`Φ(r)(t) = (C_r(t) - Y(t) - m_r(t)(M_r(t) - B)) / B`. -/
noncomputable def phiFun (M : Model) (ν : Measure IState) (B : ℝ)
    (g : LinftyW (lebesgueOn M.T)) (t : ℝ) : ℝ :=
  phiAt B ((M.rateModel g).mr t) ((M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) t)
    ((M.rateModel g).aggC ν ((M.rateModel g).optPlan ν) t) (M.aggY ν t)

variable {M : Model}

lemma t4_measurable_yq (M : Model) :
    Measurable fun q : ℝ × (IState × Path) => M.y (state q.2.1.2 q.1 q.2.2) := by
  have hst : Measurable fun q : ℝ × (IState × Path) => state q.2.1.2 q.1 q.2.2 :=
    measurable_bool_dep (f := fun b (q : ℝ × (IState × Path)) => state b q.1 q.2.2)
      measurable_snd.fst.snd (fun b => measurable_state_comp b measurable_fst measurable_snd.snd)
  exact (measurable_from_top (f := M.y)).comp hst

lemma t4_measurable_aggY (M : Model) (ν : Measure IState) [IsProbabilityMeasure ν] :
    Measurable (M.aggY ν) :=
  ((t4_measurable_yq M).stronglyMeasurable.integral_prod_right' (ν := M.popP ν)).measurable

lemma t4_measurable_aggW (M : Model) (ν : Measure IState) [IsProbabilityMeasure ν]
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) : Measurable (M.aggW ν c) :=
  ((M.measurable_pw_joint hc.meas).stronglyMeasurable.integral_prod_right'
    (ν := M.popP ν)).measurable

lemma t4_measurable_aggC (M : Model) (ν : Measure IState) [IsProbabilityMeasure ν]
    {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) : Measurable (M.aggC ν c) :=
  (hc.meas.stronglyMeasurable.integral_prod_right' (ν := M.popP ν)).measurable

lemma t4_abs_aggY_le (M : Model) (ν : Measure IState) [IsProbabilityMeasure ν] (t : ℝ) :
    |M.aggY ν t| ≤ M.y true := by
  have h := norm_integral_le_of_norm_le_const (μ := M.popP ν) (f := fun p => M.yPath p t)
    (C := M.y true) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.yPath_bounds p t).1]; exact (M.yPath_bounds p t).2)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Wealth stays in `[a̲, Ā]` on `[0, T]`, for almost every household. -/
lemma t4_wealth_bounds {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c) :
    ∀ᵐ p ∂(M.popP ν), ∀ σ ∈ Icc 0 M.T, M.abar ≤ M.pw c σ p ∧ M.pw c σ p ≤ M.lkAmax A0 := by
  filter_upwards [hf, M.ae_popP_of_ae hsupp] with p hp hA σ hσ
  exact ⟨(hp σ hσ.1).2, (M.lemma19_i_path (A0 := max A0 0) (le_max_right _ _)
    (le_trans hA.2 (le_max_left _ _)) (j := p.1.2) (c := sec c p.1) (ω := p.2)
    (fun s => hc.nonneg s _) (hp M.T M.hT.le).1).1 σ hσ⟩

lemma t4_abs_aggW_le {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c)
    {t : ℝ} (ht : t ∈ Icc 0 M.T) : |M.aggW ν c t| ≤ |M.abar| + |M.lkAmax A0| := by
  have h := norm_integral_le_of_norm_le_const (μ := M.popP ν) (f := fun p => M.pw c t p)
    (C := |M.abar| + |M.lkAmax A0|) (by
      filter_upwards [t4_wealth_bounds hsupp hc hf] with p hp
      obtain ⟨h1, h2⟩ := hp t ht
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le M.abar, le_abs_self (M.lkAmax A0),
        abs_nonneg M.abar, abs_nonneg (M.lkAmax A0)])
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Optimal aggregate consumption is bounded on `[0, T]` by the bound (14). -/
lemma t4_abs_aggC_le (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) (hf : M.PFeasI ν c)
    (hb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 M.T)), |M.aggC ν c t| ≤ M.Cbar A0 := by
  have h := st_cons_bound htail hsupp hc hf hb hopt
  filter_upwards [ae_dates_of_ae (M := M) (P := fun q => c q.1 q.2 ≤ M.Cbar A0) h] with t ht
  have h2 := norm_integral_le_of_norm_le_const (μ := M.popP ν) (f := fun p => c t p)
    (C := M.Cbar A0) (by
      filter_upwards [ht.2] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _)]
      exact hp)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
  exact h2

/-- The bound on `|phiAt|` by bounds on its arguments. -/
lemma t4_abs_phiAt_le {B m W C Y Lm Wb Cb Yb : ℝ} (hm : |m| ≤ Lm) (hW : |W| ≤ Wb) (hC : |C| ≤ Cb)
    (hY : |Y| ≤ Yb) : |phiAt B m W C Y| ≤ (Cb + Yb + Lm * (Wb + |B|)) / |B| := by
  unfold phiAt
  rw [abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg B)
  have hL : 0 ≤ Lm := le_trans (abs_nonneg _) hm
  have h1 : |m * (W - B)| ≤ Lm * (Wb + |B|) := by
    rw [abs_mul]
    exact mul_le_mul hm (le_trans (abs_sub _ _) (add_le_add hW le_rfl)) (abs_nonneg _) hL
  calc |C - Y - m * (W - B)| ≤ |C - Y| + |m * (W - B)| := abs_sub _ _
    _ ≤ |C| + |Y| + |m * (W - B)| := by linarith [abs_sub C Y]
    _ ≤ Cb + Yb + Lm * (Wb + |B|) := by linarith

lemma t4_measurable_phiFun (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) :
    Measurable (M.phiFun ν B g) := by
  obtain ⟨hcP, -, -, -⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
  unfold phiFun phiAt
  exact (((t4_measurable_aggC _ ν hcP).sub (t4_measurable_aggY M ν)).sub
    ((M.rateModel g).measurable_mr.mul
      ((t4_measurable_aggW _ ν hcP).sub measurable_const))).div_const B

/-- `Φ(r)` is essentially bounded on `[0, T]`. -/
theorem memLp_phiFun (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) :
    MemLp (M.phiFun ν B g) ⊤ (lebesgueOn M.T) := by
  obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
  refine memLp_top_of_bound (M.t4_measurable_phiFun hsupp B g).aestronglyMeasurable
    ((M.Cbar A0 + M.y true + M.Lth * ((|M.abar| + |M.lkAmax A0|) + |B|)) / |B|) ?_
  filter_upwards [t4_abs_aggC_le (rateModel_tail g) (M := M.rateModel g) hsupp hcP hcF hcB hcV,
    ae_restrict_mem measurableSet_Icc] with t hC ht
  rw [Real.norm_eq_abs]
  refine t4_abs_phiAt_le ?_ (t4_abs_aggW_le (M := M.rateModel g) hsupp hcP hcF ht) hC
    (t4_abs_aggY_le M ν t)
  rw [abs_of_nonneg (mr_nonneg (M := M.rateModel g) t)]
  exact mr_le (rateModel_tail g) ht

open Classical in
/-- **The map `Φ` of (4)** on `L∞(0, T)` with the weak star topology:
`Φ(r)(t) = (C_r(t) - Y(t) - m_r(t)(M_r(t) - B)) / B` on `[0, T]`, where `C_r` and `M_r` are
aggregate consumption and wealth under the optimal plan for the rate path `r` (extended by `r∞`
after `T`). The function is essentially bounded (`memLp_phiFun`), so the `else` branch is never
taken when the initial law satisfies 1.E. -/
noncomputable def PhiMap (M : Model) (ν : Measure IState) (B : ℝ)
    (g : LinftyW (lebesgueOn M.T)) : LinftyW (lebesgueOn M.T) :=
  if h : MemLp (M.phiFun ν B g) ⊤ (lebesgueOn M.T) then (ofW (lebesgueOn M.T)).symm (h.toLp _)
  else 0

lemma PhiMap_ae (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) :
    ofW (lebesgueOn M.T) (M.PhiMap ν B g) =ᵐ[lebesgueOn M.T] M.phiFun ν B g := by
  have h := M.memLp_phiFun hsupp B g
  unfold PhiMap
  simp only [h, ↓reduceDIte, LinearEquiv.apply_symm_apply]
  exact h.coeFn_toLp

lemma pairing_PhiMap (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) (h : Lp ℝ 1 (lebesgueOn M.T)) :
    pairingₗ (lebesgueOn M.T) (M.PhiMap ν B g) h =
      ∫ t, M.phiFun ν B g t * h t ∂(lebesgueOn M.T) := by
  change pairing (lebesgueOn M.T) (ofW (lebesgueOn M.T) (M.PhiMap ν B g)) h = _
  rw [pairing_apply]
  refine integral_congr_ae ?_
  filter_upwards [M.PhiMap_ae hsupp B g] with t ht
  rw [ht]

end Map

/-! ## Lemma 21 for `Φ`: continuity on the band -/

section Continuity

/-- The band with the weak star topology is pseudo metrizable, hence a sequential space: it embeds
in a closed ball of the weak star dual of the separable space `L¹(0, T)`, which is compact
(Banach–Alaoglu) and therefore metrizable. -/
lemma t4_sequentialSpace (T lo hi : ℝ) : SequentialSpace (bandW (lebesgueOn T) lo hi) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  obtain ⟨K, hKdef⟩ : ∃ K : Set (WeakDual ℝ (Lp ℝ 1 (lebesgueOn T))),
      K = WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (|lo| + |hi|) := ⟨_, rfl⟩
  have hK : IsCompact K := by
    rw [hKdef]; exact WeakDual.isCompact_closedBall 0 (|lo| + |hi|)
  have : TopologicalSpace.MetrizableSpace K :=
    WeakDual.metrizable_of_isCompact ℝ (Lp ℝ 1 (lebesgueOn T)) K hK
  have hmem : ∀ x : bandW (lebesgueOn T) lo hi, toWeakDual (lebesgueOn T) x.val ∈ K := by
    intro x
    rw [hKdef, mem_preimage, mem_closedBall_zero_iff]
    exact norm_pairing_le (lebesgueOn T) x.property
  have hind : Topology.IsInducing (fun x : bandW (lebesgueOn T) lo hi =>
      (⟨toWeakDual (lebesgueOn T) x.val, hmem x⟩ : K)) :=
    (Topology.IsInducing.subtypeVal.of_comp_iff).mp
      ((isInducing_toWeakDual (lebesgueOn T)).comp Topology.IsInducing.subtypeVal)
  have : TopologicalSpace.PseudoMetrizableSpace (bandW (lebesgueOn T) lo hi) :=
    hind.pseudoMetrizableSpace
  infer_instance

variable {M : Model}

/-- The part of `Φ(r)` that does not involve aggregate consumption:
`D_r(t) = Y(t) + m_r(t) (M_r(t) - B)`. -/
noncomputable def t4D (M : Model) (ν : Measure IState) (B : ℝ) (g : LinftyW (lebesgueOn M.T))
    (t : ℝ) : ℝ :=
  M.aggY ν t + (M.rateModel g).mr t * ((M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) t - B)

lemma t4_measurable_D (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) : Measurable (M.t4D ν B g) := by
  obtain ⟨hcP, -, -, -⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
  unfold t4D
  exact (t4_measurable_aggY M ν).add
    ((M.rateModel g).measurable_mr.mul ((t4_measurable_aggW _ ν hcP).sub measurable_const))

lemma t4_abs_D_le (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    |M.t4D ν B g t| ≤ M.y true + M.Lth * ((|M.abar| + |M.lkAmax A0|) + |B|) := by
  obtain ⟨hcP, hcF, -, -⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
  unfold t4D
  have hm := mr_le (rateModel_tail g) ht
  have hm0 := mr_nonneg (M := M.rateModel g) t
  have hW := t4_abs_aggW_le (M := M.rateModel g) hsupp hcP hcF ht
  have hY := t4_abs_aggY_le M ν t
  have h1 : |(M.rateModel g).mr t * ((M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) t - B)|
      ≤ M.Lth * ((|M.abar| + |M.lkAmax A0|) + |B|) := by
    rw [abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul hm (le_trans (abs_sub _ _) (add_le_add hW le_rfl)) (abs_nonneg _)
      (le_trans hm0 hm)
  exact le_trans (abs_add_le _ _) (add_le_add hY h1)

/-- `∫ Φ(r) h = (∫ C_r h - ∫ D_r h) / B` for `h ∈ L¹(0, T)`. -/
lemma t4_split (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) (h : Lp ℝ 1 (lebesgueOn M.T)) :
    ∫ t, M.phiFun ν B g t * h t ∂(lebesgueOn M.T) =
      ((∫ t, (M.rateModel g).aggC ν ((M.rateModel g).optPlan ν) t * h t ∂(lebesgueOn M.T)) -
        ∫ t, M.t4D ν B g t * h t ∂(lebesgueOn M.T)) / B := by
  obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
  have hh := L1.integrable_coeFn h
  have hCi : Integrable (fun t => (M.rateModel g).aggC ν ((M.rateModel g).optPlan ν) t * h t)
      (lebesgueOn M.T) := by
    refine (hh.norm.const_mul (M.Cbar A0)).mono'
      ((t4_measurable_aggC _ ν hcP).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [t4_abs_aggC_le (rateModel_tail g) (M := M.rateModel g) hsupp hcP hcF hcB hcV]
      with t ht
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hDi : Integrable (fun t => M.t4D ν B g t * h t) (lebesgueOn M.T) := by
    refine (hh.norm.const_mul (M.y true + M.Lth * ((|M.abar| + |M.lkAmax A0|) + |B|))).mono'
      ((M.t4_measurable_D hsupp B g).aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (M.t4_abs_D_le hsupp B g ht) (norm_nonneg _)
  have e : (fun t => M.phiFun ν B g t * h t) = fun t =>
      ((M.rateModel g).aggC ν ((M.rateModel g).optPlan ν) t * h t - M.t4D ν B g t * h t) / B := by
    funext t
    unfold phiFun phiAt t4D
    ring
  rw [e, integral_div, integral_sub hCi hDi]

/-- **The pairing of `Φ(r_n)` with `h ∈ L¹(0, T)` converges** when `r_n → r` weakly star in the
band: the proof of Theorem 4 from Lemma 21. -/
theorem t4_tendsto (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) {xs : ℕ → LinftyW (lebesgueOn M.T)}
    {x : LinftyW (lebesgueOn M.T)} (hxs : ∀ n, xs n ∈ bandW (lebesgueOn M.T) M.rlo M.rhi)
    (hx : x ∈ bandW (lebesgueOn M.T) M.rlo M.rhi) (hlim : Tendsto xs atTop (𝓝 x))
    (h : Lp ℝ 1 (lebesgueOn M.T)) :
    Tendsto (fun n => ∫ t, M.phiFun ν B (xs n) t * h t ∂(lebesgueOn M.T)) atTop
      (𝓝 (∫ t, M.phiFun ν B x t * h t ∂(lebesgueOn M.T))) := by
  have htail := rateModel_tail (M := M) x
  have hprim : ∀ n, (M.rateModel (xs n)).toPrimitives = (M.rateModel x).toPrimitives :=
    fun n => rfl
  have htails : ∀ n, (M.rateModel (xs n)).Tail := fun n => rateModel_tail (xs n)
  have hsupp0 : (M.rateModel x).Supp ν A0 := hsupp
  -- Step 1 of Lemma 21: returns converge at each date
  have hR : ∀ t ∈ Icc 0 (M.rateModel x).T,
      Tendsto (fun n => (M.rateModel (xs n)).R t) atTop (𝓝 ((M.rateModel x).R t)) := by
    intro t ht
    have e : (fun n => (M.rateModel (xs n)).R t) = fun n => pairingₗ (lebesgueOn M.T) (xs n)
        (indicatorConstLp 1 (measurableSet_Ioc (a := (0:ℝ)) (b := t)) (measure_ne_top _ _)
          (1:ℝ)) := by
      funext n
      exact rateModel_R (hxs n) ht
    rw [e, rateModel_R hx ht]
    exact ((WeakBilin.eval_continuous (pairingₗ (lebesgueOn M.T)) _).tendsto x).comp hlim
  have hRu := lemma21_R_uniform hprim hR
  -- the optimal plans
  have hspec : ∀ n, IsPPlan ((M.rateModel (xs n)).optPlan ν) ∧
      (M.rateModel (xs n)).PFeasI ν ((M.rateModel (xs n)).optPlan ν) ∧
      (M.rateModel (xs n)).JI ν ((M.rateModel (xs n)).optPlan ν) ≠ ⊥ ∧
      (M.rateModel (xs n)).JI ν ((M.rateModel (xs n)).optPlan ν) = (M.rateModel (xs n)).VI ν :=
    fun n => optPlan_spec (htails n) (M := M.rateModel (xs n)) hsupp
  obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec htail (M := M.rateModel x) hsupp
  have hmr := lemma21_mr_uniform htail hprim htails hRu
  have hW := lemma21_wealth_uniform htail hprim htails hRu hsupp0 (fun n => (hspec n).1)
    (fun n => (hspec n).2.1) (fun n => (hspec n).2.2.1) (fun n => (hspec n).2.2.2) hcP hcF hcB hcV
  have hC := lemma21_cons_weak htail hprim htails hRu hsupp0 (fun n => (hspec n).1)
    (fun n => (hspec n).2.1) (fun n => (hspec n).2.2.1) (fun n => (hspec n).2.2.2) hcP hcF hcB hcV
    (φ := fun t => h t) (L1.integrable_coeFn h)
  -- aggregate consumption converges weakly
  have hpop : ∀ n, (M.rateModel (xs n)).popP ν = (M.rateModel x).popP ν :=
    fun n => st_popP_congr (hprim n) ν
  have h1 : Tendsto (fun n => ∫ t, (M.rateModel (xs n)).aggC ν ((M.rateModel (xs n)).optPlan ν) t *
      h t ∂(lebesgueOn M.T)) atTop
      (𝓝 (∫ t, (M.rateModel x).aggC ν ((M.rateModel x).optPlan ν) t * h t ∂(lebesgueOn M.T))) := by
    have e1 : (fun n => ∫ t, (M.rateModel (xs n)).aggC ν ((M.rateModel (xs n)).optPlan ν) t *
        h t ∂(lebesgueOn M.T)) = fun n => ∫ t in Icc 0 (M.rateModel x).T,
          h t * ∫ p, (M.rateModel (xs n)).optPlan ν t p ∂((M.rateModel x).popP ν) := by
      funext n
      unfold aggC
      rw [hpop n]
      exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
    have e2 : ∫ t, (M.rateModel x).aggC ν ((M.rateModel x).optPlan ν) t * h t ∂(lebesgueOn M.T) =
        ∫ t in Icc 0 (M.rateModel x).T,
          h t * ∫ p, (M.rateModel x).optPlan ν t p ∂((M.rateModel x).popP ν) := by
      unfold aggC
      exact integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
    rw [e1, e2]
    exact hC
  -- the rest converges at every date of `[0, T]`, boundedly
  have h2 : Tendsto (fun n => ∫ t, M.t4D ν B (xs n) t * h t ∂(lebesgueOn M.T)) atTop
      (𝓝 (∫ t, M.t4D ν B x t * h t ∂(lebesgueOn M.T))) := by
    have hh := L1.integrable_coeFn h
    refine tendsto_integral_of_dominated_convergence
      (fun t => (M.y true + M.Lth * ((|M.abar| + |M.lkAmax A0|) + |B|)) * ‖h t‖)
      (fun n => (M.t4_measurable_D hsupp B (xs n)).aestronglyMeasurable.mul
        hh.aestronglyMeasurable) (hh.norm.const_mul _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (M.t4_abs_D_le hsupp B (xs n) ht) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      refine Tendsto.mul_const _ ?_
      have hmt := hmr.tendsto_at ht
      have hWt := hW.tendsto_at ht
      unfold t4D
      refine tendsto_const_nhds.add (hmt.mul ?_)
      have e : (fun n => (M.rateModel (xs n)).aggW ν ((M.rateModel (xs n)).optPlan ν) t - B) =
          fun n => ∫ p, (M.rateModel (xs n)).pw ((M.rateModel (xs n)).optPlan ν) t p
            ∂((M.rateModel x).popP ν) - B := by
        funext n
        unfold aggW
        rw [hpop n]
      rw [e]
      exact hWt.sub_const B
  have e : ∀ g, ∫ t, M.phiFun ν B g t * h t ∂(lebesgueOn M.T) =
      ((∫ t, (M.rateModel g).aggC ν ((M.rateModel g).optPlan ν) t * h t ∂(lebesgueOn M.T)) -
        ∫ t, M.t4D ν B g t * h t ∂(lebesgueOn M.T)) / B := fun g => M.t4_split hsupp B g h
  simp only [e]
  exact (h1.sub h2).div_const B

/-- **Lemma 21 for `Φ`: the map `Φ` is weak star continuous on the band.** This is the hypothesis
`lemma21` of `theorem4_band`. -/
theorem lemma21_PhiMap (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ) :
    ContinuousOn (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi) := by
  have := t4_sequentialSpace M.T M.rlo M.rhi
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro xs x hlim
  have hlim' : Tendsto (fun n => (xs n).val) atTop (𝓝 x.val) :=
    (continuous_subtypeVal.tendsto x).comp hlim
  change Tendsto (fun n => M.PhiMap ν B (xs n).val) atTop (𝓝 (M.PhiMap ν B x.val))
  rw [WeakBilin.tendsto_iff_forall_eval_tendsto _ (pairingₗ_injective _)]
  intro h
  simp only [M.pairing_PhiMap hsupp B]
  exact M.t4_tendsto hsupp B (fun n => (xs n).property) x.property hlim' h

end Continuity

/-! ## Lemma 18 for the model -/

section FixedPoint

variable {M : Model}

/-- The product rule behind the law of motion: with `R(t) = ∫₀ᵗ r` and `G` integrable on `[0, t]`,
`e^{R(t)} (A + ∫₀ᵗ e^{-R} G) = A + ∫₀ᵗ (r e^{R} (A + ∫₀^s e^{-R} G) + G)`. -/
lemma t4_product (M : Model) {G : ℝ → ℝ} {t : ℝ} (hG : IntervalIntegrable G volume 0 t) (A : ℝ) :
    exp (M.R t) * (A + ∫ s in (0:ℝ)..t, exp (-M.R s) * G s) =
      A + ∫ s in (0:ℝ)..t,
        (M.r s * (exp (M.R s) * (A + ∫ u in (0:ℝ)..s, exp (-M.R u) * G u)) + G s) := by
  have hII := M.intervalIntegrable_r
  have hB : 0 ≤ M.rhat := M.rhat_nonneg
  have hRac : AbsolutelyContinuousOnInterval M.R 0 t :=
    (hII 0 t).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hrange : MapsTo M.R (uIcc 0 t) (Icc (-(M.rhat * |t|)) (M.rhat * |t|)) := by
    intro x hx
    have h1 := M.R_lip x 0
    rw [M.R_zero, sub_zero, sub_zero] at h1
    have hx' : |x| ≤ |t| := by
      rcases le_total 0 t with h | h
      · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
      · rw [uIcc_of_ge h] at hx; rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]
    have h2 : M.rhat * |x| ≤ M.rhat * |t| := mul_le_mul_of_nonneg_left hx' hB
    have h3 := abs_le.mp (le_trans h1 h2)
    exact ⟨h3.1, h3.2⟩
  have hEac : AbsolutelyContinuousOnInterval (exp ∘ M.R) 0 t :=
    (lipschitzOn_exp (M.rhat * |t|)).comp_absolutelyContinuousOnInterval hrange hRac
  have hgI : IntervalIntegrable (fun s => exp (-M.R s) * G s) volume 0 t :=
    hG.continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have hXac : AbsolutelyContinuousOnInterval
      (fun x => A + ∫ s in (0:ℝ)..x, exp (-M.R s) * G s) 0 t := by
    have h1 := hgI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) 0 t :=
      (LipschitzWith.const A).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h0.fun_add h1
  have hmain := hEac.integral_deriv_mul_eq_sub hXac
  have hint : ∫ x in (0:ℝ)..t, (deriv (exp ∘ M.R) x *
      (A + ∫ s in (0:ℝ)..x, exp (-M.R s) * G s) +
        (exp ∘ M.R) x * deriv (fun x => A + ∫ s in (0:ℝ)..x, exp (-M.R s) * G s) x) =
      ∫ x in (0:ℝ)..t,
        (M.r x * (exp (M.R x) * (A + ∫ u in (0:ℝ)..x, exp (-M.R u) * G u)) + G x) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hII 0 t).ae_hasDerivAt_integral, hgI.ae_hasDerivAt_integral] with x hx1 hx2 hx
    have hxI : x ∈ uIcc 0 t := uIoc_subset_uIcc hx
    have hR : HasDerivAt M.R (M.r x) x := hx1 hxI 0 left_mem_uIcc
    have hX : HasDerivAt (fun x => A + ∫ s in (0:ℝ)..x, exp (-M.R s) * G s)
        (exp (-M.R x) * G x) x := (hx2 hxI 0 left_mem_uIcc).const_add A
    have hE : HasDerivAt (exp ∘ M.R) (exp (M.R x) * M.r x) x := hR.exp
    rw [hE.deriv, hX.deriv]
    simp only [Function.comp]
    have e : exp (M.R x) * exp (-M.R x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination G x * e
  rw [hint] at hmain
  simp only [Function.comp, M.R_zero, exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero] at hmain
  linarith

/-- Initial wealth integrates to `∫ a dG₀`. -/
lemma t4_integral_initWealth (M : Model) (ν : Measure IState) [IsProbabilityMeasure ν] :
    ∫ p, p.1.1 ∂(M.popP ν) = ∫ x, x.1 ∂ν := by
  have e : (M.popP ν).map Prod.fst = ν := by
    unfold popP; rw [← Measure.fst, Measure.fst_compProd]
  have h := integral_map (μ := M.popP ν) (φ := Prod.fst) measurable_fst.aemeasurable
    (f := fun x : IState => x.1) measurable_fst.aestronglyMeasurable
  rw [e] at h
  exact h.symm

/-- **Lemma 18, the law of motion of aggregate wealth.** For a plan that is bounded on `[0, T]`
(every optimal plan is, by (14)), aggregate wealth satisfies
`M(t) = ∫ a dG₀ + ∫₀ᵗ (Y + r M - C)` at every date of `[0, T]`: it is absolutely continuous, with
`Ṁ = Y + r M - C` almost everywhere. -/
theorem lawOfMotion {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c) {Cb : ℝ}
    (hb : ∀ᵐ q ∂(M.pmeasI ν), q.1 ∈ Icc 0 M.T → c q.1 q.2 ≤ Cb) {t : ℝ} (ht : t ∈ Icc 0 M.T) :
    M.aggW ν c t = (∫ x, x.1 ∂ν) +
      ∫ s in (0:ℝ)..t, (M.aggY ν s + M.r s * M.aggW ν c s - M.aggC ν c s) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ,
      G = fun s => ∫ p, (M.y (state p.1.2 s p.2) - c s p) ∂(M.popP ν) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    have hq : Measurable fun q : ℝ × (IState × Path) => M.y (state q.2.1.2 q.1 q.2.2) - c q.1 q.2 :=
      (t4_measurable_yq M).sub hc.meas
    rw [hG]
    exact (hq.stronglyMeasurable.integral_prod_right' (ν := M.popP ν)).measurable
  -- for almost every date of `[0, T]`, consumption is bounded for almost every household
  have hdates := ae_dates_of_ae (M := M) (P := fun q => c q.1 q.2 ≤ Cb) hb
  have hGb : ∀ᵐ s ∂(volume.restrict (Icc 0 M.T)), ‖G s‖ ≤ M.y true + |Cb| := by
    filter_upwards [hdates] with s hs
    have h := norm_integral_le_of_norm_le_const (μ := M.popP ν)
      (f := fun p => M.y (state p.1.2 s p.2) - c s p) (C := M.y true + |Cb|) (by
        filter_upwards [hs.2] with p hp
        have hy := M.y_le (state p.1.2 s p.2)
        have hy0 := M.y_nonneg (state p.1.2 s p.2)
        have hc0 := hc.nonneg s p
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [le_abs_self Cb])
    rw [probReal_univ, mul_one] at h
    rw [hG]
    exact h
  have hGT : IntegrableOn G (Icc 0 M.T) :=
    Integrable.of_bound hGm.aestronglyMeasurable _ hGb
  have hGI : ∀ u ∈ Icc 0 M.T, IntervalIntegrable G volume 0 u := fun u hu =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1).mpr
      (hGT.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hu.2)))
  -- aggregate wealth at date-zero prices
  have hW : ∀ u ∈ Icc 0 M.T, M.aggW ν c u =
      exp (M.R u) * ((∫ x, x.1 ∂ν) + ∫ s in (0:ℝ)..u, exp (-M.R s) * G s) := by
    intro u hu
    unfold aggW
    rw [st_aggW hsupp hc hb hu, hG, t4_integral_initWealth]
  rw [hW t ht, M.t4_product (hGI t ht)]
  congr 1
  -- the integrands agree almost everywhere on `[0, t]`
  refine intervalIntegral.integral_congr_ae ?_
  have hsplit : ∀ᵐ s ∂(volume.restrict (Icc 0 M.T)),
      G s = M.aggY ν s - M.aggC ν c s := by
    filter_upwards [hdates] with s hs
    have hyi : Integrable (fun p : IState × Path => M.y (state p.1.2 s p.2)) (M.popP ν) :=
      Integrable.of_bound (measurable_from_top.comp (measurable_state_pop s)).aestronglyMeasurable
        (M.y true) (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _)
    have hcm : Measurable fun p => c s p := hc.meas.comp (measurable_const.prodMk measurable_id)
    have hci : Integrable (fun p => c s p) (M.popP ν) :=
      Integrable.of_bound hcm.aestronglyMeasurable |Cb| (by
        filter_upwards [hs.2] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _ _)]
        exact le_trans hp (le_abs_self _))
    rw [hG]
    simp only
    rw [integral_sub hyi hci]
    rfl
  have hsplit' := (ae_restrict_iff' measurableSet_Icc).mp hsplit
  filter_upwards [hsplit'] with s hs hsI
  rw [uIoc_of_le ht.1] at hsI
  have hsT : s ∈ Icc 0 M.T := ⟨hsI.1.le, le_trans hsI.2 ht.2⟩
  rw [← hW s hsT, hs hsT]
  ring

/-- The law of motion with the optimal plan: the integrand is integrable on `[0, T]` and
aggregate wealth is continuous on `[0, T]`. -/
lemma t4_continuousOn_aggW (htail : M.Tail) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 : ℝ} (hsupp : M.Supp ν A0) {c : ℝ → IState × Path → ℝ} (hc : IsPPlan c)
    (hf : M.PFeasI ν c) (hb : M.JI ν c ≠ ⊥) (hopt : M.JI ν c = M.VI ν) :
    IntegrableOn (fun s => M.aggY ν s + M.r s * M.aggW ν c s - M.aggC ν c s) (Icc 0 M.T) ∧
      ContinuousOn (M.aggW ν c) (Icc 0 M.T) := by
  have hF : IntegrableOn (fun s => M.aggY ν s + M.r s * M.aggW ν c s - M.aggC ν c s)
      (Icc 0 M.T) := by
    refine Integrable.of_bound (((t4_measurable_aggY M ν).add (M.hr_meas.mul
      (t4_measurable_aggW M ν hc))).sub (t4_measurable_aggC M ν hc)).aestronglyMeasurable
      (M.y true + M.rhat * (|M.abar| + |M.lkAmax A0|) + M.Cbar A0) ?_
    filter_upwards [t4_abs_aggC_le htail hsupp hc hf hb hopt, ae_restrict_mem measurableSet_Icc]
      with s hC hs
    have hY := t4_abs_aggY_le M ν s
    have hW := t4_abs_aggW_le hsupp hc hf hs
    have hr := M.abs_r_le s
    have h1 : |M.r s * M.aggW ν c s| ≤ M.rhat * (|M.abar| + |M.lkAmax A0|) := by
      rw [abs_mul]; exact mul_le_mul hr hW (abs_nonneg _) M.rhat_nonneg
    rw [Real.norm_eq_abs]
    calc |M.aggY ν s + M.r s * M.aggW ν c s - M.aggC ν c s| ≤
          |M.aggY ν s + M.r s * M.aggW ν c s| + |M.aggC ν c s| := abs_sub _ _
      _ ≤ |M.aggY ν s| + |M.r s * M.aggW ν c s| + |M.aggC ν c s| := by
          linarith [abs_add_le (M.aggY ν s) (M.r s * M.aggW ν c s)]
      _ ≤ _ := by linarith
  refine ⟨hF, ?_⟩
  have hprim : ContinuousOn (fun x => (∫ x, x.1 ∂ν) +
      ∫ s in (0:ℝ)..x, (M.aggY ν s + M.r s * M.aggW ν c s - M.aggC ν c s)) (Icc 0 M.T) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (a := (0:ℝ)) (b := M.T) (μ := volume)
      (f := fun s => M.aggY ν s + M.r s * M.aggW ν c s - M.aggC ν c s)
      (by rw [uIcc_of_le M.hT.le]; exact hF)
    rw [uIcc_of_le M.hT.le] at h
    exact continuousOn_const.add h
  refine hprim.congr fun t ht => ?_
  exact lawOfMotion hsupp hc (st_cons_bound htail hsupp hc hf hb hopt) ht

/-- **Lemma 18 for the model, fixed points clear the market.** If `Φ(r) = r` for `r` in the band,
aggregate wealth under the optimal plan equals `B` at every date of `[0, T]` (the gap `M_r - B`
solves `Ṁ = (r - m_r)(M - B)` from `0`; Gronwall). -/
theorem lemma18_model (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B)
    {g : LinftyW (lebesgueOn M.T)} (hg : g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi)
    (hfix : M.PhiMap ν B g = g) :
    ∀ t ∈ Icc 0 M.T, (M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) t = B := by
  have htail := rateModel_tail (M := M) g
  obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec htail (M := M.rateModel g) hsupp
  have hbound := st_cons_bound htail (M := M.rateModel g) hsupp hcP hcF hcB hcV
  have hcont := (t4_continuousOn_aggW htail (M := M.rateModel g) hsupp hcP hcF hcB hcV).2
  -- the fixed point property, almost everywhere on `[0, T]`
  have hfixae : ∀ᵐ s ∂volume, s ∈ Icc 0 M.T →
      (M.rateModel g).r s = M.phiFun ν B g s := by
    have h1 := M.PhiMap_ae hsupp B g
    rw [hfix] at h1
    have h2 := (ae_restrict_iff' measurableSet_Icc).mp h1
    filter_upwards [h2, rateModel_r_ae hg] with s hs1 hs2 hs
    rw [hs2 hs, hs1 hs]
  refine lemma18_fixed_point_clears (T := M.T) (L := M.rhat + M.Lth) hB
    (r := (M.rateModel g).r) (m := fun s => if s ∈ Icc 0 M.T then (M.rateModel g).mr s else 0)
    (C := (M.rateModel g).aggC ν ((M.rateModel g).optPlan ν)) (Y := (M.rateModel g).aggY ν)
    (fun s => ?_) hcont (fun t ht => ?_) ?_
  · have hr := (M.rateModel g).abs_r_le s
    have hm : |(if s ∈ Icc 0 M.T then (M.rateModel g).mr s else 0)| ≤ M.Lth := by
      split_ifs with hs
      · rw [abs_of_nonneg (mr_nonneg (M := M.rateModel g) s)]
        exact mr_le htail hs
      · rw [abs_zero]; exact M.Lth_pos.le
    exact le_trans (abs_sub _ _) (add_le_add hr hm)
  · rw [← hmean]
    exact lawOfMotion (M := M.rateModel g) hsupp hcP hbound ht
  · filter_upwards [hfixae] with s hs hsI
    have hsI' : s ∈ Icc 0 M.T := ⟨hsI.1.le, hsI.2⟩
    rw [hs hsI']
    simp only [hsI', ↓reduceIte]
    rfl

/-- **Lemma 18 for the model, market clearing gives a fixed point.** If aggregate wealth under the
optimal plan equals `B` at every date of `[0, T]`, then `Φ(r) = r`. -/
theorem lemma18_model_converse (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B)
    {g : LinftyW (lebesgueOn M.T)} (hg : g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi)
    (hclear : ∀ t ∈ Icc 0 M.T, (M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) t = B) :
    M.PhiMap ν B g = g := by
  have htail := rateModel_tail (M := M) g
  obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec htail (M := M.rateModel g) hsupp
  have hbound := st_cons_bound htail (M := M.rateModel g) hsupp hcP hcF hcB hcV
  have hF := (t4_continuousOn_aggW htail (M := M.rateModel g) hsupp hcP hcF hcB hcV).1
  have hint : IntervalIntegrable (fun s => (M.rateModel g).aggY ν s +
      (M.rateModel g).r s * (M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) s -
        (M.rateModel g).aggC ν ((M.rateModel g).optPlan ν) s) volume 0 M.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le M.hT.le).mpr hF
  have h := lemma18_clearing_fixed_point (T := M.T) hB
    (m := (M.rateModel g).mr) hint (fun t ht => by
      rw [← hmean]; exact lawOfMotion (M := M.rateModel g) hsupp hcP hbound ht) hclear
  -- `Φ(r) = r` almost everywhere on `[0, T]`
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioo 0 M.T)),
      M.phiFun ν B g s = ofW (lebesgueOn M.T) g s := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
    filter_upwards [h, rateModel_r_ae hg] with s hs1 hs2 hs
    rw [← hs2 ⟨hs.1.le, hs.2.le⟩, hs1 hs]
    rfl
  have h2 : ∀ᵐ s ∂(lebesgueOn M.T), M.phiFun ν B g s = ofW (lebesgueOn M.T) g s := by
    change ∀ᵐ s ∂(volume.restrict (Icc 0 M.T)), _
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact h1
  refine Lp.ext ?_
  filter_upwards [M.PhiMap_ae hsupp B g, h2] with s hs1 hs2
  exact hs1.trans hs2

/-- **Lemma 18 for the model.** For `r` in the band, `Φ(r) = r` if and only if the optimal plan
clears the bond market at every date of `[0, T]`. -/
theorem lemma18_model_iff (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B)
    {g : LinftyW (lebesgueOn M.T)} (hg : g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi) :
    M.PhiMap ν B g = g ↔
      ∀ t ∈ Icc 0 M.T, (M.rateModel g).aggW ν ((M.rateModel g).optPlan ν) t = B :=
  ⟨M.lemma18_model hsupp hB hmean hg, M.lemma18_model_converse hsupp hB hmean hg⟩

end FixedPoint

/-! ## Theorem 4 for the model -/

section Existence

/-- **Definition 1 (equilibrium) for a rate path `g` in `L∞(0, T)`.** For the model whose rate path
is `g` on `[0, T]` (almost everywhere) and `r∞` after `T`, a plan `c` maximizes `J_r` over plans
that keep wealth above the limit on `[0, T]`, with a finite value, and bonds clear: with `G(t)` the
law of `(a(t), j(t))`, `∫ a dG(t) = E a(t) = B` at every date of `[0, T]`. On the band
`ess sup r ≤ r̄ < r_c` (the field `hceil` of the primitives). -/
def IsEquilibrium (M : Model) (ν : Measure IState) (B : ℝ) (g : LinftyW (lebesgueOn M.T)) :
    Prop :=
  (∀ᵐ t ∂(lebesgueOn M.T), (M.rateModel g).r t = ofW (lebesgueOn M.T) g t) ∧
  ∃ c, IsPPlan c ∧ (M.rateModel g).PFeas ν c ∧ (M.rateModel g).Jr ν c ≠ ⊥ ∧
    (M.rateModel g).Jr ν c = (M.rateModel g).Vr ν ∧
    ∀ t ∈ Icc 0 M.T, (M.rateModel g).aggW ν c t = B

/-- **Lemma 18 for the model: fixed points of `Φ` in the band are equilibria.** This is the
hypothesis `lemma18` of `theorem4_band`. -/
theorem lemma18_equilibrium (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B)
    {g : LinftyW (lebesgueOn M.T)} (hg : g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi)
    (hfix : M.PhiMap ν B g = g) : M.IsEquilibrium ν B g := by
  have htail := rateModel_tail (M := M) g
  obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec htail (M := M.rateModel g) hsupp
  obtain ⟨hF, hrB, hrV⟩ := (M.rateModel g).optr_of_optI htail hsupp hcP hcF hcB hcV
  exact ⟨(ae_restrict_iff' measurableSet_Icc).mpr (rateModel_r_ae hg),
    (M.rateModel g).optPlan ν, hcP, hF, hrB, hrV, M.lemma18_model hsupp hB hmean hg hfix⟩

/-- **Theorem 4 for the model (existence under an invariant band).** Let the primitives of `M`
satisfy Assumption 1 with `r̲ ≤ r∞ ≤ r̄ < r_c`, and let the initial law `ν` be supported in
`[a̲, A₀] × {1, 2}` with mean wealth `B > 0`. If `Φ` maps the band `𝒦(r̲, r̄)` into itself, there is
an equilibrium whose rate path lies in `𝒦(r̲, r̄)`. Lemma 21 (`lemma21_PhiMap`) and Lemma 18
(`lemma18_equilibrium`) discharge the hypotheses `lemma21` and `lemma18` of `theorem4_band`. -/
theorem theorem4_model (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B)
    (invariant : MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
      (bandW (lebesgueOn M.T) M.rlo M.rhi)) :
    ∃ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, M.IsEquilibrium ν B g :=
  theorem4_band (le_trans M.hlo M.hhi) (M.lemma21_PhiMap hsupp B) invariant
    (fun _ hg hfix => M.lemma18_equilibrium hsupp hB hmean hg hfix)


/-! ## Theorems 5 and 8 and Corollary 9 for the model: existence -/

/-- `Φ` maps the band into itself as soon as `Φ(r)(t) ∈ [r̲, r̄]` for almost every `t ∈ [0, T]`,
for every `r` in the band. -/
lemma mapsTo_PhiMap (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 : ℝ}
    (hsupp : M.Supp ν A0) (B : ℝ)
    (h : ∀ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, ∀ᵐ t ∂(lebesgueOn M.T),
      M.rlo ≤ M.phiFun ν B g t ∧ M.phiFun ν B g t ≤ M.rhi) :
    MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
      (bandW (lebesgueOn M.T) M.rlo M.rhi) := by
  intro g hg
  change ∀ᵐ t ∂(lebesgueOn M.T), M.rlo ≤ ofW (lebesgueOn M.T) (M.PhiMap ν B g) t ∧
    ofW (lebesgueOn M.T) (M.PhiMap ν B g) t ≤ M.rhi
  filter_upwards [M.PhiMap_ae hsupp B g, h g hg] with t h1 h2
  rw [h1]
  exact h2

/-- **Theorem 5 for the model** (`γ ≥ 1`). Under conditions (5) and (6), with `Y` aggregate
income, `Φ` maps the band `𝒦(r̲, r̄)` into itself, and an equilibrium exists whose rate path lies
in `𝒦(r̲, r̄)`. -/
theorem theorem5_model (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B) (hγ : 1 ≤ M.γ)
    {mlo mhi Hbar Ymin Ymax : ℝ}
    (hY : ∀ t ∈ Icc 0 M.T, Ymin ≤ M.aggY ν t ∧ M.aggY ν t ≤ Ymax)
    (hmlo : ∀ t ∈ Icc 0 M.T,
      mlo ≤ PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rlo M.rinf M.T t)
    (hmhi : ∀ t ∈ Icc 0 M.T,
      PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rhi M.rinf M.T t ≤ mhi)
    (hHbar : ∀ t ∈ Icc 0 M.T, M.y true * PathBounds.Pint M.rlo M.rinf (M.T - t) ≤ Hbar)
    (condL : mlo * (B + -M.abar) - Ymax ≥ M.rlo * B)
    (condU : mhi * (B + Hbar) - Ymin ≤ M.rhi * B) :
    MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
        (bandW (lebesgueOn M.T) M.rlo M.rhi) ∧
      ∃ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, M.IsEquilibrium ν B g := by
  have hmaps := M.mapsTo_PhiMap hsupp B fun g _ => by
    obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
    exact theorem5_maps_band_model (rateModel_tail g) (M := M.rateModel g) hsupp hγ hcP hcF hcB
      hcV hB hY hmlo hmhi hHbar condL condU
  exact ⟨hmaps, M.theorem4_model hsupp hB hmean hmaps⟩

/-- **Theorem 8 for the model** (`γ ≤ 1`, `p = (1-γ)/γ`). Under conditions (8) and (9), with `Y`
aggregate income, `Φ` maps the band `𝒦(r̲, r̄)` into itself, and an equilibrium exists whose rate
path lies in `𝒦(r̲, r̄)`. -/
theorem theorem8_model (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B) (hγ : M.γ ≤ 1)
    {mlo' Hbar Ymax : ℝ} (hY : ∀ t ∈ Icc 0 M.T, M.aggY ν t ≤ Ymax)
    (hmlo : ∀ t ∈ Icc 0 M.T,
      mlo' ≤ PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rhi M.rinf M.T t)
    (hHbar : ∀ t ∈ Icc 0 M.T, M.y true * PathBounds.Pint M.rlo M.rinf (M.T - t) ≤ Hbar)
    (sign : B + (1 + (1 - M.γ) / M.γ) * -M.abar - (1 - M.γ) / M.γ * Hbar ≥ 0)
    (condL : mlo' * (B + (1 + (1 - M.γ) / M.γ) * -M.abar - (1 - M.γ) / M.γ * Hbar) - Ymax ≥
      M.rlo * B)
    (condU : ∀ t ∈ Icc 0 M.T,
      PathBounds.mRate (PathBounds.thetaCRRA M.ρ M.γ) M.rlo M.rinf M.T t *
        (B + M.y true * PathBounds.Pint M.rlo M.rinf (M.T - t)) - M.aggY ν t ≤ M.rhi * B) :
    MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
        (bandW (lebesgueOn M.T) M.rlo M.rhi) ∧
      ∃ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, M.IsEquilibrium ν B g := by
  have hmaps := M.mapsTo_PhiMap hsupp B fun g _ => by
    obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
    exact theorem8_maps_band_model (rateModel_tail g) (M := M.rateModel g) hsupp hγ hcP hcF hcB
      hcV hB hY hmlo hHbar sign condL condU
  exact ⟨hmaps, M.theorem4_model hsupp hB hmean hmaps⟩

/-- **Corollary 9 for the model** (`γ ≤ 1`, income shares at their ergodic values, so that
aggregate income is a constant `Y`). Under conditions (10) and (11), `Φ` maps the band into itself,
and an equilibrium exists whose rate path lies in the band. -/
theorem corollary9_model (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B Y : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B) (hγ : M.γ ≤ 1)
    (hYc : ∀ t ∈ Icc 0 M.T, M.aggY ν t = Y) (hlo : 0 < M.rlo)
    (hthhi : 0 < theta M.ρ ((1 - M.γ) / M.γ) M.rhi) (hY : 0 ≤ Y)
    (condLstar : theta M.ρ ((1 - M.γ) / M.γ) M.rhi * (B + (1 + (1 - M.γ) / M.γ) * -M.abar -
      (1 - M.γ) / M.γ * M.y true / M.rlo) - Y ≥ M.rlo * B)
    (condUstar : theta M.ρ ((1 - M.γ) / M.γ) M.rlo * (B + M.y true / M.rlo) - Y ≤ M.rhi * B) :
    MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
        (bandW (lebesgueOn M.T) M.rlo M.rhi) ∧
      ∃ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, M.IsEquilibrium ν B g := by
  have hmaps := M.mapsTo_PhiMap hsupp B fun g _ => by
    obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
    have h := corollary9_maps_band_model (rateModel_tail g) (M := M.rateModel g) hsupp hγ hcP hcF
      hcB hcV hlo hthhi hB hY condLstar condUstar
    filter_upwards [h, ae_restrict_mem measurableSet_Icc] with t ht htI
    unfold phiFun
    rw [hYc t htI]
    exact ht
  exact ⟨hmaps, M.theorem4_model hsupp hB hmean hmaps⟩

/-- **Corollary 6 for the model** (logarithmic utility, income shares at their ergodic values so
that aggregate income is a constant `Y`, and `r∞` a stationary equilibrium rate, which enters
through the stationary version of Lemma 20, `stationary_lemma20`). If the band is
`[r̲_B, r̄_B]` with `r̲_B > 0` (and `r̄_B < r_c`, the field `hceil` of the primitives), `Φ` maps it
into itself and an equilibrium exists whose rate path lies in it. -/
theorem corollary6_model (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν] {A0 B Y : ℝ}
    (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B) (hγ : M.γ = 1)
    (hYc : ∀ t ∈ Icc 0 M.T, M.aggY ν t = Y) (hY0 : 0 < Y) (hY : Y ≤ M.y true)
    (stationary_lemma20 : Y + M.rinf * B ≥ M.ρ * (B + -M.abar))
    (hlo_def : M.rlo = M.ρ - (Y - M.ρ * -M.abar) / B)
    (hhi_def : M.rhi = M.ρ + (M.ρ * M.y true / M.rlo - Y) / B) (hlo : 0 < M.rlo) :
    MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
        (bandW (lebesgueOn M.T) M.rlo M.rhi) ∧
      ∃ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, M.IsEquilibrium ν B g := by
  have hmaps := M.mapsTo_PhiMap hsupp B fun g _ => by
    obtain ⟨hcP, hcF, hcB, hcV⟩ := optPlan_spec (rateModel_tail g) (M := M.rateModel g) hsupp
    have h := corollary6_maps_band_model (rateModel_tail g) (M := M.rateModel g) hsupp hγ hcP hcF
      hcB hcV hB hY0 hY stationary_lemma20 hlo_def hhi_def hlo
    have hγ' : (M.rateModel g).γ = 1 := hγ
    filter_upwards [h, ae_restrict_mem measurableSet_Icc] with t ht htI
    unfold phiFun
    rw [hYc t htI, ← mpc_eq_mr, hγ']
    exact ht
  exact ⟨hmaps, M.theorem4_model hsupp hB hmean hmaps⟩

end Existence

end Model

end MFG.Household
