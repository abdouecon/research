import MFGExistence.Standard

/-!
# Theorem 4 (existence under an invariant band)

The paper's proof applies the Schauder–Tychonoff theorem to the map `Φ` on the band `𝒦`
in the weak star topology of `L^∞(0,T)`. The band is compact by the Banach–Alaoglu theorem,
`Φ` is continuous by Lemma 21, and fixed points are equilibria by Lemma 18. This file proves
the step that combines them, for any Hausdorff locally convex space of rate paths.
-/

namespace MFG

/-- **Theorem 4.** If the band `K` is a nonempty compact convex set of rate paths, the map
`Φ` is continuous on `K` (Lemma 21) and maps `K` into itself, and every fixed point of `Φ` in
`K` is an equilibrium (Lemma 18), then an equilibrium exists in `K`. -/
theorem theorem4_existence
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {K : Set E} (banachAlaoglu : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {Φ : E → E} (lemma21 : ContinuousOn Φ K) (invariant : Set.MapsTo Φ K K)
    {IsEquilibrium : E → Prop} (lemma18 : ∀ r ∈ K, Φ r = r → IsEquilibrium r) :
    ∃ r ∈ K, IsEquilibrium r := by
  obtain ⟨r, hr, hfix⟩ := schauder_tychonoff banachAlaoglu hconv hne lemma21 invariant
  exact ⟨r, hr, lemma18 r hr hfix⟩

end MFG
