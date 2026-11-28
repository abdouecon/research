import Mathlib

/-!
# Standard theorems used by the paper that are not in Mathlib

Each result here is a classical, published theorem. It is stated as an `axiom`
because Mathlib does not contain it yet. No result of the paper itself is stated
as an axiom. `#print axioms` on any theorem of this package lists exactly which
of these it uses.
-/

/-- **Schauder–Tychonoff fixed point theorem** (Tychonoff, *Math. Ann.* 111, 1935).
A continuous self map of a nonempty compact convex subset of a Hausdorff locally
convex real topological vector space has a fixed point. -/
axiom schauder_tychonoff
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {f : E → E} (hf : ContinuousOn f K) (hmaps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x

/-- **The dual of `L¹`** (F. Riesz; Rudin, *Real and Complex Analysis*, 3rd ed., 1987,
Theorem 6.16; Folland, *Real Analysis*, 2nd ed., 1999, Theorem 6.15). For a finite measure `μ`
(the theorem holds for every σ-finite one), every continuous linear functional on `L¹(μ)` is
integration against a function in `L∞(μ)`. Mathlib has the map `L∞ → (L¹)*`,
`f ↦ (g ↦ ∫ f g)` (`ContinuousLinearMap.lpPairing`), but not its surjectivity. Together with
Mathlib's Banach–Alaoglu theorem (`WeakDual.isCompact_closedBall`) it gives the weak star
compactness of the band in Theorem 4 (`MFG.Band.isCompact_bandW`). -/
axiom L1_dual_surjective {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsFiniteMeasure μ] (φ : StrongDual ℝ (MeasureTheory.Lp ℝ 1 μ)) :
    ∃ f : MeasureTheory.Lp ℝ ⊤ μ, ∀ g : MeasureTheory.Lp ℝ 1 μ, φ g = ∫ x, f x * g x ∂μ

/-- **Komlós's theorem** (J. Komlós, "A generalization of a problem of Steinhaus", *Acta Math.
Acad. Sci. Hungar.* 18 (1967), 217–229; see also Schwartz, *Proc. Amer. Math. Soc.* 97 (1986)).
Every sequence of functions that is bounded in `L¹` of a finite measure space has a subsequence
whose Cesàro means, and those of every further subsequence, converge almost everywhere to one
integrable function. The theorem is stated for probability spaces; for a finite measure it
follows by normalization. Lemma 19 uses it to obtain an optimal consumption plan as the limit of
Cesàro means of a maximizing sequence. -/
axiom komlos {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    [MeasureTheory.IsFiniteMeasure μ] (f : ℕ → α → ℝ)
    (hf : ∀ n, MeasureTheory.Integrable (f n) μ) (hb : ∃ C, ∀ n, ∫ x, |f n x| ∂μ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧ MeasureTheory.Integrable g μ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ᵐ x ∂μ,
        Filter.Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), f (φ (ψ n)) x) / (N + 1))
          Filter.atTop (nhds (g x))
