import MFGExistence.OverhangModel

/-!
# The stationary bound behind Corollary 6

Corollary 6 assumes that income shares start at their ergodic values and that `r∞` is a
stationary equilibrium rate. Its proof uses the second assumption only through the stationary
version of the lower bound (15) of Lemma 20: in a stationary equilibrium with aggregate wealth `B`
and aggregate consumption `Y + r∞ B`, `Y + r∞ B ≥ ρ (B + |a̲|)`. The model version of the
corollary, `corollary6_model`, takes that inequality as its hypothesis `stationary_lemma20`. This
file derives it from a stationary equilibrium.

`IsStationaryEq M G∞ B` is a stationary equilibrium with bond supply `B` at the rate `r∞`, stated
for plans as Definition 1 is: a distribution `G∞` of states with mean `B`, and an optimal plan of
the stationary problem (the problem on `[0, ∞)` with the constant rate `r∞`, `M.lkInf`) under
which the state `(a(t), j(t))` has the law `G∞` at every date. As for the initial distribution in
Assumption 1.E, `G∞` has bounded support.

* `stationary_lemma20_model`: with logarithmic utility, a stationary equilibrium with bond supply
  `B` satisfies `Y∞ + r∞ B ≥ ρ (B + |a̲|)`, where `Y∞ = ∫ y_j dG∞` is its aggregate income.
  Aggregate wealth is `B` at every date, the law of motion gives `C = Y∞ + r∞ B` almost
  everywhere, and the lower bound (15) gives `C ≥ ρ (B + |a̲|)`.
* `corollary6_stationary`: Corollary 6 with the paper's hypotheses. The ergodic income shares are
  the income shares of `G∞`, which are invariant because `G∞` is.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology MFG.Band

namespace Model

/-- The state `(a(t), j(t))` of household `p` under the plan `c`. -/
noncomputable def stateAt (M : Model) (c : ℝ → IState × Path → ℝ) (t : ℝ) (p : IState × Path) :
    IState :=
  (M.pw c t p, state p.1.2 t p.2)

/-- **A stationary equilibrium with bond supply `B`.** A distribution `G∞` of states with
bounded support and mean `B`, and an optimal plan `c` of the stationary problem (the problem on
`[0, ∞)` with the constant rate `r∞`) under which the state `(a(t), j(t))` has the law `G∞` at
every date `t ≥ 0`. The rate `r∞` is a stationary equilibrium rate when such a `G∞` exists. -/
def IsStationaryEq (M : Model) (νs : Measure IState) (B : ℝ) : Prop :=
  IsProbabilityMeasure νs ∧ (∃ A0, M.Supp νs A0) ∧ ∫ x, x.1 ∂νs = B ∧
    ∃ c, IsPPlan c ∧ M.lkInf.PFeasI νs c ∧ M.lkInf.JI νs c ≠ ⊥ ∧
      M.lkInf.JI νs c = M.lkInf.VI νs ∧
      ∀ t, 0 ≤ t → (M.lkInf.popP νs).map (M.lkInf.stateAt c t) = νs

/-- The state map is measurable. -/
lemma measurable_stateAt (M : Model) {c : ℝ → IState × Path → ℝ}
    (hc : Measurable (Function.uncurry c)) (t : ℝ) : Measurable (M.stateAt c t) :=
  ((measurable_pw_joint M hc).comp (measurable_const.prodMk measurable_id)).prodMk
    (measurable_state_pop t)

variable {M : Model}

/-- When the state has the law `G` at date `t`, aggregate wealth at `t` is the mean of `G`. -/
lemma aggW_of_law {ν νs : Measure IState} {c : ℝ → IState × Path → ℝ}
    (hc : Measurable (Function.uncurry c)) {t : ℝ} (h : (M.popP ν).map (M.stateAt c t) = νs) :
    M.aggW ν c t = ∫ x, x.1 ∂νs := by
  have hm := (M.measurable_stateAt hc t).aemeasurable (μ := M.popP ν)
  rw [← h, integral_map hm measurable_fst.aestronglyMeasurable]
  rfl

/-- When the state has the law `G` at date `t`, aggregate income at `t` is `∫ y_j dG`. -/
lemma aggY_of_law {ν νs : Measure IState} {c : ℝ → IState × Path → ℝ}
    (hc : Measurable (Function.uncurry c)) {t : ℝ} (h : (M.popP ν).map (M.stateAt c t) = νs) :
    M.aggY ν t = ∫ x, M.y x.2 ∂νs := by
  have hm := (M.measurable_stateAt hc t).aemeasurable (μ := M.popP ν)
  rw [← h, integral_map (f := fun x : IState => M.y x.2) hm ((measurable_from_top (f := M.y)).comp
    measurable_snd).aestronglyMeasurable]
  rfl

/-- Aggregate income depends on the initial distribution only through its income shares. -/
lemma aggY_congr_shares {ν ν' : Measure IState} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : ν.map Prod.snd = ν'.map Prod.snd) (t : ℝ) : M.aggY ν t = M.aggY ν' t := by
  -- the expected income at `t` of a household that starts in state `b`
  obtain ⟨F, hF⟩ : ∃ F : Bool → ℝ, F = fun b => ∫ ω, M.y (state b t ω) ∂(M.P b) := ⟨_, rfl⟩
  have hyq : Measurable fun p : IState × Path => M.y (state p.1.2 t p.2) :=
    (measurable_from_top (f := M.y)).comp (measurable_state_pop t)
  have hbound : ∀ p : IState × Path, ‖M.y (state p.1.2 t p.2)‖ ≤ M.y true := fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _
  have key : ∀ (μ : Measure IState) [IsProbabilityMeasure μ],
      M.aggY μ t = ∫ b, F b ∂(μ.map Prod.snd) := by
    intro μ _
    have hint : Integrable (fun p : IState × Path => M.y (state p.1.2 t p.2)) (M.popP μ) :=
      Integrable.of_bound hyq.aestronglyMeasurable (M.y true) (ae_of_all _ hbound)
    unfold aggY yPath popP
    rw [Measure.integral_compProd hint, integral_map measurable_snd.aemeasurable
      (measurable_from_top (f := F)).aestronglyMeasurable, hF]
    rfl
  rw [key ν, key ν', h]

end Model

/-! ## The stationary bound -/

namespace Model

/-- If the primitive of `f` from `0` vanishes on `[0, T]`, then `f = 0` almost everywhere on
`(0, T)`. -/
lemma ae_zero_of_primitive_zero {T : ℝ} {f : ℝ → ℝ} (hint : IntervalIntegrable f volume 0 T)
    (h0 : ∀ t ∈ Icc 0 T, ∫ s in (0 : ℝ)..t, f s = 0) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioo 0 T → f s = 0 := by
  filter_upwards [hint.ae_hasDerivAt_integral] with s hs hsI
  have hsT : (0 : ℝ) ≤ T := le_trans hsI.1.le hsI.2.le
  have hd := hs (by rw [uIcc_of_le hsT]; exact ⟨hsI.1.le, hsI.2.le⟩)
    0 (by rw [uIcc_of_le hsT]; exact ⟨le_refl 0, hsT⟩)
  have hzero : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) 0 s := by
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with x hx
    exact h0 x ⟨hx.1.le, hx.2.le⟩
  exact hd.unique hzero

/-- **The stationary version of Lemma 20 (log utility), aggregated.** In a stationary
equilibrium with bond supply `B`, aggregate income `Y∞ = ∫ y_j dG∞` satisfies
`Y∞ + r∞ B ≥ ρ (B + |a̲|)`: this is the hypothesis `stationary_lemma20` of Corollary 6. -/
theorem stationary_lemma20_model (M : Model) (hγ : M.γ = 1) {νs : Measure IState} {B : ℝ}
    (hs : M.IsStationaryEq νs B) :
    (∫ x, M.y x.2 ∂νs) + M.rinf * B ≥ M.ρ * (B + -M.abar) := by
  obtain ⟨hprob, ⟨A0, hsupp⟩, hmean, c, hc, hf, hJb, hopt, hlaw⟩ := hs
  have := hprob
  have htail : M.lkInf.Tail := M.lkInf_tail
  have hsuppS : M.lkInf.Supp νs A0 := hsupp
  have hγS : M.lkInf.γ = 1 := hγ
  have hrS : ∀ s, M.lkInf.r s = M.rinf := fun _ => rfl
  -- aggregate wealth is `B` and aggregate income is `Y∞` at every date
  have hW : ∀ t, 0 ≤ t → M.lkInf.aggW νs c t = B := fun t ht => by
    rw [aggW_of_law hc.meas (hlaw t ht), hmean]
  have hY : ∀ t, 0 ≤ t → M.lkInf.aggY νs t = ∫ x, M.y x.2 ∂νs := fun t ht =>
    aggY_of_law hc.meas (hlaw t ht)
  -- the law of motion: the primitive of `Y + r M - C` vanishes on `[0, T]`
  have hbound := st_cons_bound htail hsuppS hc hf hJb hopt
  have hF := (t4_continuousOn_aggW (M := M.lkInf) htail hsuppS hc hf hJb hopt).1
  have hint : IntervalIntegrable (fun s => M.lkInf.aggY νs s +
      M.lkInf.r s * M.lkInf.aggW νs c s - M.lkInf.aggC νs c s) volume 0 M.lkInf.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le M.lkInf.hT.le).mpr hF
  have hzero := ae_zero_of_primitive_zero hint fun t ht => by
    have h := lawOfMotion (M := M.lkInf) hsuppS hc hbound ht
    rw [hW t ht.1, hmean] at h
    linarith
  -- the lower bound (15), aggregated
  have hlow := (ae_restrict_iff' measurableSet_Icc).mp
    (lemma20_log_aggregate_model (M := M.lkInf) htail hsuppS hγS hc hf hJb hopt)
  -- a date in `(0, T)` where both hold
  have hT : (0 : ℝ) < M.lkInf.T := M.lkInf.hT
  have hne : volume.restrict (Ioo (0 : ℝ) M.lkInf.T) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hT).ne'
  have : (ae (volume.restrict (Ioo (0 : ℝ) M.lkInf.T))).NeBot := ae_neBot.mpr hne
  have hall : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) M.lkInf.T)),
      (s ∈ Ioo 0 M.lkInf.T → M.lkInf.aggY νs s + M.lkInf.r s * M.lkInf.aggW νs c s -
        M.lkInf.aggC νs c s = 0) ∧
      (s ∈ Icc 0 M.lkInf.T → M.lkInf.ρ * (M.lkInf.aggW νs c s - M.lkInf.abar) ≤
        M.lkInf.aggC νs c s) ∧ s ∈ Ioo 0 M.lkInf.T :=
    (ae_restrict_of_ae hzero).and ((ae_restrict_of_ae hlow).and
      (ae_restrict_mem measurableSet_Ioo))
  obtain ⟨s, h1, h2, hsI⟩ := hall.exists
  have hsI' : s ∈ Icc 0 M.lkInf.T := ⟨hsI.1.le, hsI.2.le⟩
  have e1 := h1 hsI
  have e2 := h2 hsI'
  rw [hW s hsI.1.le, hY s hsI.1.le, hrS] at e1
  rw [hW s hsI.1.le] at e2
  have hρ : M.lkInf.ρ = M.ρ := rfl
  have ha : M.lkInf.abar = M.abar := rfl
  rw [hρ, ha] at e2
  linarith

/-- In a stationary equilibrium, aggregate income `∫ y_j dG∞` lies in `(0, y₂]`. -/
lemma stationary_income_bounds (M : Model) {νs : Measure IState} [IsProbabilityMeasure νs] :
    0 < ∫ x, M.y x.2 ∂νs ∧ ∫ x, M.y x.2 ∂νs ≤ M.y true := by
  have hm : Measurable fun x : IState => M.y x.2 :=
    (measurable_from_top (f := M.y)).comp measurable_snd
  have hint : Integrable (fun x : IState => M.y x.2) νs :=
    Integrable.of_bound hm.aestronglyMeasurable (M.y true) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _)
  constructor
  · calc (0 : ℝ) < M.y false := M.hy1
      _ = ∫ _x, M.y false ∂νs := by simp
      _ ≤ ∫ x, M.y x.2 ∂νs := integral_mono (integrable_const _) hint fun x => by
          cases x.2
          · exact le_rfl
          · exact M.hy12.le
  · calc ∫ x, M.y x.2 ∂νs ≤ ∫ _x, M.y true ∂νs :=
          integral_mono hint (integrable_const _) fun x => M.y_le _
      _ = M.y true := by simp

/-- **Corollary 6 for the model, with the paper's hypotheses.** Logarithmic utility; `r∞` is a
stationary equilibrium rate: `G∞` is a stationary equilibrium with bond supply `B`, with
aggregate income `Y = ∫ y_j dG∞`; and income shares start at their ergodic values, those of
`G∞`, so that aggregate income is `Y` at every date. With `r̲_B = ρ - (Y - ρ |a̲|)/B > 0` and
`r̄_B = ρ + (ρ y₂/r̲_B - Y)/B` (below the ceiling, the field `hceil` of the primitives), `Φ` maps
the band `[r̲_B, r̄_B]` into itself and an equilibrium exists whose rate path lies in it. -/
theorem corollary6_stationary (M : Model) {ν : Measure IState} [IsProbabilityMeasure ν]
    {A0 B : ℝ} (hsupp : M.Supp ν A0) (hB : 0 < B) (hmean : ∫ x, x.1 ∂ν = B) (hγ : M.γ = 1)
    {νs : Measure IState} (hstat : M.IsStationaryEq νs B)
    (hshares : ν.map Prod.snd = νs.map Prod.snd)
    (hlo_def : M.rlo = M.ρ - ((∫ x, M.y x.2 ∂νs) - M.ρ * -M.abar) / B)
    (hhi_def : M.rhi = M.ρ + (M.ρ * M.y true / M.rlo - ∫ x, M.y x.2 ∂νs) / B)
    (hlo : 0 < M.rlo) :
    MapsTo (M.PhiMap ν B) (bandW (lebesgueOn M.T) M.rlo M.rhi)
        (bandW (lebesgueOn M.T) M.rlo M.rhi) ∧
      ∃ g ∈ bandW (lebesgueOn M.T) M.rlo M.rhi, M.IsEquilibrium ν B g := by
  have hs20 := stationary_lemma20_model M hγ hstat
  obtain ⟨hprob, -, -, c, hc, -, -, -, hlaw⟩ := hstat
  have := hprob
  have hYc : ∀ t ∈ Icc 0 M.T, M.aggY ν t = ∫ x, M.y x.2 ∂νs := fun t ht => by
    rw [aggY_congr_shares hshares t]
    exact aggY_of_law (M := M.lkInf) hc.meas (hlaw t ht.1)
  obtain ⟨hY0, hY⟩ := stationary_income_bounds M (νs := νs)
  exact corollary6_model M hsupp hB hmean hγ hYc hY0 hY hs20 hlo_def hhi_def hlo

end Model

end MFG.Household
