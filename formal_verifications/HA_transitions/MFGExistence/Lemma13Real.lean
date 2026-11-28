import MFGExistence.Lemma13Euler

/-!
# Lemma 13: real analysis along one path

Step 2 of the proof of Lemma 13 gives `Λ(u) ≤ Λ(t)` for almost every pair of dates `t < u`
without an income switch in between; Step 3 gives `Λ(t) ≤ Λ(u) + L (u - t)` for almost every such
pair where wealth is positive. This file proves the facts about real functions that turn these
pairwise statements into one-sided and two-sided limits along a set of full measure:

* `l13_antitoneOn_ae`: an inequality for almost every pair makes `g` antitone on a set of full
  measure (the argument of Step 2: for two good dates, a date in between that is good for both);
* `l13_tendsto_right`, `l13_tendsto_left`: one-sided limits of a function antitone on a set;
* `l13_tendsto_of_noJump`: the two-sided limit when the one-sided limits agree;
* `l13_ae_pairs`: a property that holds for every lag `d` and almost every date and household
  holds, for almost every household, for almost every pair of dates `t ≤ u` with `d = u - t`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Antitone functions on sets of full measure -/

/-- **From almost every pair to a set of full measure.** If `g u ≤ g t` for almost every pair
`t < u` in `(α, β)`, then `g` is antitone on a set of full measure in `(α, β)`. -/
lemma l13_antitoneOn_ae {g : ℝ → ℝ} {α β : ℝ}
    (H : ∀ᵐ z ∂((volume : Measure ℝ).prod volume), z.1 < z.2 → z.1 ∈ Ioo α β →
      z.2 ∈ Ioo α β → g z.2 ≤ g z.1) :
    ∃ G : Set ℝ, G ⊆ Ioo α β ∧ (∀ᵐ t ∂volume, t ∈ Ioo α β → t ∈ G) ∧ AntitoneOn g G := by
  have hF : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ u ∂(volume : Measure ℝ),
      t < u → t ∈ Ioo α β → u ∈ Ioo α β → g u ≤ g t :=
    Measure.ae_ae_of_ae_prod H
  have hB : ∀ᵐ u ∂(volume : Measure ℝ), ∀ᵐ t ∂(volume : Measure ℝ),
      t < u → t ∈ Ioo α β → u ∈ Ioo α β → g u ≤ g t :=
    ae_ae_swap (p := fun z : ℝ × ℝ => z.1 < z.2 → z.1 ∈ Ioo α β → z.2 ∈ Ioo α β →
      g z.2 ≤ g z.1) H
  refine ⟨{t | t ∈ Ioo α β ∧ (∀ᵐ u ∂(volume : Measure ℝ),
      t < u → t ∈ Ioo α β → u ∈ Ioo α β → g u ≤ g t) ∧
      (∀ᵐ u ∂(volume : Measure ℝ), u < t → u ∈ Ioo α β → t ∈ Ioo α β → g t ≤ g u)},
    fun t ht => ht.1, ?_, ?_⟩
  · filter_upwards [hF, hB] with t h1 h2 ht using ⟨ht, h1, h2⟩
  · intro t ht u hu htu
    rcases eq_or_lt_of_le htu with h | h
    · rw [h]
    · have hpos : (volume : Measure ℝ) (Ioo t u) ≠ 0 := by
        rw [Real.volume_Ioo]; simp [h]
      have hall : ∀ᵐ w ∂(volume.restrict (Ioo t u)), w ∈ Ioo t u ∧
          (t < w → t ∈ Ioo α β → w ∈ Ioo α β → g w ≤ g t) ∧
          (w < u → w ∈ Ioo α β → u ∈ Ioo α β → g u ≤ g w) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae ht.2.1,
          ae_restrict_of_ae hu.2.2] with w hw h1 h2 using ⟨hw, h1, h2⟩
      have hne : (ae (volume.restrict (Ioo t u))).NeBot :=
        ae_neBot.mpr (fun h0 => hpos (Measure.restrict_eq_zero.mp h0))
      obtain ⟨w, hw, h1, h2⟩ := hall.exists
      have hwI : w ∈ Ioo α β := ⟨lt_trans ht.1.1 hw.1, lt_trans hw.2 hu.1.2⟩
      exact le_trans (h2 hw.2 hwI hu.1) (h1 hw.1 ht.1 hwI)

/-- The right limit of a function antitone on a set. -/
lemma l13_tendsto_right {g : ℝ → ℝ} {G : Set ℝ} (hg : AntitoneOn g G) {t0 : ℝ}
    (hne : ∃ s ∈ G, t0 < s) (hbdd : BddAbove (g '' (G ∩ Ioi t0))) :
    Tendsto g (𝓝[G ∩ Ioi t0] t0) (𝓝 (sSup (g '' (G ∩ Ioi t0)))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s0, hs0, hts0⟩ := hne
  have hnemp : (g '' (G ∩ Ioi t0)).Nonempty := ⟨g s0, s0, ⟨hs0, hts0⟩, rfl⟩
  obtain ⟨_, ⟨u1, hu1, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hnemp
    (show sSup (g '' (G ∩ Ioi t0)) - ε < sSup (g '' (G ∩ Ioi t0)) by linarith)
  refine ⟨u1 - t0, by linarith [hu1.2.out], fun x hx hdx => ?_⟩
  rw [Real.dist_eq] at hdx ⊢
  rw [abs_lt] at hdx
  have hxu : x ≤ u1 := by linarith [hdx.2]
  have h1 : g u1 ≤ g x := hg hx.1 hu1.1 hxu
  have h2 : g x ≤ sSup (g '' (G ∩ Ioi t0)) := le_csSup hbdd ⟨x, hx, rfl⟩
  rw [abs_lt]; constructor <;> linarith

/-- The left limit of a function antitone on a set. -/
lemma l13_tendsto_left {g : ℝ → ℝ} {G : Set ℝ} (hg : AntitoneOn g G) {t0 : ℝ}
    (hne : ∃ s ∈ G, s < t0) (hbdd : BddBelow (g '' (G ∩ Iio t0))) :
    Tendsto g (𝓝[G ∩ Iio t0] t0) (𝓝 (sInf (g '' (G ∩ Iio t0)))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s0, hs0, hts0⟩ := hne
  have hnemp : (g '' (G ∩ Iio t0)).Nonempty := ⟨g s0, s0, ⟨hs0, hts0⟩, rfl⟩
  obtain ⟨_, ⟨u1, hu1, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hnemp
    (show sInf (g '' (G ∩ Iio t0)) < sInf (g '' (G ∩ Iio t0)) + ε by linarith)
  refine ⟨t0 - u1, by linarith [hu1.2.out], fun x hx hdx => ?_⟩
  rw [Real.dist_eq] at hdx ⊢
  rw [abs_lt] at hdx
  have hxu : u1 ≤ x := by linarith [hdx.1]
  have h1 : g x ≤ g u1 := hg hu1.1 hx.1 hxu
  have h2 : sInf (g '' (G ∩ Iio t0)) ≤ g x := csInf_le hbdd ⟨x, hx, rfl⟩
  rw [abs_lt]; constructor <;> linarith

/-- **The two-sided limit.** If `g` is antitone on `G` and, for every `ε > 0`, there are dates of
`G` on both sides of `t₀` at which `g` differs by at most `ε`, then `g` has a limit at `t₀` along
`G`. -/
lemma l13_tendsto_of_noJump {g : ℝ → ℝ} {G : Set ℝ} (hg : AntitoneOn g G) {t0 : ℝ}
    (hj : ∀ ε > 0, ∃ t ∈ G, ∃ u ∈ G, t < t0 ∧ t0 < u ∧ g t ≤ g u + ε) :
    ∃ L, (∃ u ∈ G, g u ≤ L) ∧ Tendsto g (𝓝[G] t0) (𝓝 L) := by
  obtain ⟨t1, ht1, u1, hu1, h1, h2, -⟩ := hj 1 one_pos
  have hbdd : BddAbove (g '' (G ∩ Ioi t0)) := ⟨g t1, by
    rintro _ ⟨x, hx, rfl⟩; exact hg ht1 hx.1 (by linarith [hx.2.out])⟩
  refine ⟨sSup (g '' (G ∩ Ioi t0)), ⟨u1, hu1, le_csSup hbdd ⟨u1, ⟨hu1, h2⟩, rfl⟩⟩, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨t, ht, u, hu, htt, hut, hgu⟩ := hj (ε / 2) (by linarith)
  have hL1 : g u ≤ sSup (g '' (G ∩ Ioi t0)) := le_csSup hbdd ⟨u, ⟨hu, hut⟩, rfl⟩
  have hL2 : sSup (g '' (G ∩ Ioi t0)) ≤ g t :=
    csSup_le ⟨g u, u, ⟨hu, hut⟩, rfl⟩ (by
      rintro _ ⟨x, hx, rfl⟩; exact hg ht hx.1 (by linarith [hx.2.out]))
  refine ⟨min (t0 - t) (u - t0), lt_min (by linarith) (by linarith), fun x hx hdx => ?_⟩
  rw [Real.dist_eq] at hdx ⊢
  rw [abs_lt] at hdx
  have hx1 : t ≤ x := by linarith [hdx.1, min_le_left (t0 - t) (u - t0)]
  have hx2 : x ≤ u := by linarith [hdx.2, min_le_right (t0 - t) (u - t0)]
  have hg1 : g u ≤ g x := hg hx hu hx2
  have hg2 : g x ≤ g t := hg ht hx hx1
  rw [abs_lt]; constructor <;> linarith

/-! ## From every lag to almost every pair of dates -/

namespace Model

variable {M : Model} {ν : Measure IState}

/-- A property that holds for every lag `d`, at almost every date and for almost every household,
holds, for almost every household, at almost every pair of dates `t ≤ u`, with `d = u - t`. -/
lemma l13_ae_pairs [IsProbabilityMeasure ν] {P : ℝ → ℝ × (IState × Path) → Prop}
    (hP : MeasurableSet {z : ℝ × (ℝ × (IState × Path)) | P z.1 z.2})
    (h : ∀ d, ∀ᵐ q ∂(M.pmeasI ν), P d q) :
    ∀ᵐ p ∂(M.popP ν), ∀ᵐ w ∂((volume : Measure ℝ).prod volume), 0 ≤ w.1 →
      P (w.2 - w.1) (w.1, p) := by
  have hsf : SFinite (M.pmeasI ν) := by rw [pmeasI]; infer_instance
  -- every lag
  have h1 : ∀ᵐ z ∂((volume : Measure ℝ).prod (M.pmeasI ν)), P z.1 z.2 := by
    rw [ae_iff]
    have e : {a : ℝ × (ℝ × (IState × Path)) | ¬P a.1 a.2} =
        {z : ℝ × (ℝ × (IState × Path)) | P z.1 z.2}ᶜ := rfl
    rw [e, Measure.measure_prod_null hP.compl]
    refine Eventually.of_forall fun d => ?_
    have := h d
    rw [ae_iff] at this
    exact this
  -- reassociate
  have h2 : ∀ᵐ w ∂(((volume : Measure ℝ).prod (volume.restrict (Ici (0:ℝ)))).prod (M.popP ν)),
      P w.1.1 (w.1.2, w.2) := by
    have hmp := measurePreserving_prodAssoc (volume : Measure ℝ) (volume.restrict (Ici (0:ℝ)))
      (M.popP ν)
    have := hmp.quasiMeasurePreserving.ae (p := fun z : ℝ × (ℝ × (IState × Path)) =>
      P z.1 z.2) h1
    exact this
  have h3 := ae_ae_swap h2
  filter_upwards [h3] with p hp
  -- the pairs of dates
  have hres : (volume : Measure ℝ).prod (volume.restrict (Ici (0:ℝ))) =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ici 0) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hres, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ici)] at hp
  have hmp : MeasurePreserving (fun w : ℝ × ℝ => (w.2 - w.1, w.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
    have h1 := measurePreserving_prod_neg_add (volume : Measure ℝ) (volume : Measure ℝ)
    have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).comp h1
    convert h2 using 2 with w
    simp [Prod.swap, neg_add_eq_sub]
  have := hmp.quasiMeasurePreserving.ae hp
  filter_upwards [this] with w hw hw0
  exact hw ⟨trivial, hw0⟩

end Model

end MFG.Household
