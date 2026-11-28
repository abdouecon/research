# Group 2 integration note: path bounds and band compactness

Files added by this group: `MFGExistence/PathBounds.lean`, `MFGExistence/BandCompact.lean`.
One axiom was appended to `MFGExistence/Standard.lean` (no existing line changed):
`L1_dual_surjective`, the duality `(L¹)* = L∞` for a finite measure (F. Riesz; Rudin, *Real
and Complex Analysis*, 3rd ed., Theorem 6.16; Folland, *Real Analysis*, 2nd ed., Theorem 6.15).
Mathlib has the map `L∞ → (L¹)*` (`ContinuousLinearMap.lpPairing`) and Banach–Alaoglu
(`WeakDual.isCompact_closedBall`) but not the surjectivity. No result of the paper is an axiom.

Both files build with `lake build MFGExistence.PathBounds` and
`lake build MFGExistence.BandCompact`, with no `sorry` and no warnings of their own.
`BandCompact.lean` imports `PathBounds.lean` (for `inBand_extend`).

## 1. Lines to add to `MFGExistence.lean`

```lean
import MFGExistence.PathBounds
import MFGExistence.BandCompact
```

## 2. Lines to add to `Audit.lean` (it already has `open MFG`)

```lean
#print axioms MFG.PathBounds.mpc_bounds_of_one_le_gamma
#print axioms MFG.PathBounds.mpc_bounds_of_gamma_le_one
#print axioms MFG.PathBounds.mpc_log
#print axioms MFG.PathBounds.mRate_eq_mConst
#print axioms MFG.PathBounds.pvUnit_constPath
#print axioms MFG.PathBounds.pvUnit_le
#print axioms MFG.PathBounds.pvIncome_le
#print axioms MFG.PathBounds.pvIncome_le_PV
#print axioms MFG.PathBounds.humanWealth_le
#print axioms MFG.PathBounds.humanWealth_two_state_le
#print axioms MFG.theorem5_along_path
#print axioms MFG.theorem8_along_path
#print axioms MFG.theorem5_maps_band
#print axioms MFG.theorem8_maps_band
#print axioms MFG.corollary6_maps_band
#print axioms MFG.corollary9_maps_band
#print axioms MFG.Band.pairingₗ_injective
#print axioms MFG.Band.isInducing_toWeakDual
#print axioms MFG.Band.convex_bandW
#print axioms MFG.Band.bandW_nonempty
#print axioms MFG.Band.image_bandW
#print axioms MFG.Band.isCompact_bandW
#print axioms MFG.theorem4_band
#print axioms MFG.inBand_extend
```

Output (`lake env lean` on a file importing both modules):

```
'MFG.PathBounds.mpc_bounds_of_one_le_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.mpc_bounds_of_gamma_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.mpc_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.pvUnit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.pvIncome_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.pvIncome_le_PV' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.humanWealth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.humanWealth_two_state_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.mRate_eq_mConst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.PathBounds.pvUnit_constPath' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.theorem5_along_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.theorem8_along_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.theorem5_maps_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.theorem8_maps_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.corollary6_maps_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.corollary9_maps_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.Band.convex_bandW' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.Band.bandW_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.Band.pairingₗ_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.Band.isInducing_toWeakDual' depends on axioms: [propext, Classical.choice, Quot.sound]
'MFG.Band.image_bandW' depends on axioms: [L1_dual_surjective, propext, Classical.choice, Quot.sound]
'MFG.Band.isCompact_bandW' depends on axioms: [L1_dual_surjective, propext, Classical.choice, Quot.sound]
'MFG.theorem4_band' depends on axioms: [L1_dual_surjective, propext, schauder_tychonoff, Classical.choice, Quot.sound]
'MFG.inBand_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 3. README changes

Replace the sentence on axioms in the introduction with:

> Besides Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), it uses
> two axioms in `MFGExistence/Standard.lean`, both classical theorems that Mathlib does not
> contain: `schauder_tychonoff`, the Schauder–Tychonoff fixed point theorem (Tychonoff 1935),
> and `L1_dual_surjective`, the duality `(L¹)* = L∞` (F. Riesz; Rudin, *Real and Complex
> Analysis*, Theorem 6.16). Only `theorem4_existence` and `theorem4_band` use the first, and
> only the weak star compactness of the band (`Band.isCompact_bandW`, `theorem4_band`) uses the
> second. No result of the paper is stated as an axiom.

Replace these rows of the table:

| Paper result | Lean theorem | What is proved | Inputs not yet formalized |
|---|---|---|---|
| Theorem 4 (existence, invariant band) | `theorem4_existence`, `theorem4_band`, `Band.isCompact_bandW`, `Band.convex_bandW`, `Band.bandW_nonempty` | the Schauder–Tychonoff step; the band `𝒦 ⊆ L∞(0,T)` is nonempty, convex and compact in the weak star topology `σ(L∞, L¹)`, which is Hausdorff and locally convex | Lemma 21 (continuity of Φ) |
| Theorem 5 (conditions, γ ≥ 1) | `theorem5_pointwise`, `theorem5_along_path`, `theorem5_maps_band` | Φ(r)(t) ∈ [r̲, r̄] at almost every date, for every path in the band, with the bounds on m_r and human wealth proved | Lemma 20 bounds |
| Corollary 6 (log utility) | `corollary6_band`, `corollary6_maps_band`, `PV_le_inv`, `PV_eq_integral` | the band satisfies all conditions of Theorem 5 for every horizon, and Φ maps it into itself | stationary version of Lemma 20; Lemma 20 along the path |
| Theorem 8 (conditions, γ ≤ 1) | `theorem8_pointwise`, `theorem8_along_path`, `theorem8_maps_band` | Φ(r)(t) ∈ [r̲, r̄] at almost every date, for every path in the band, with the bounds on m_r and human wealth proved | Lemmas 7 and 20 |
| Corollary 9 (elasticity in (1,2]) | `corollary9_conditions`, `corollary9_symmetric`, `corollary9_maps_band`, `mConst_ge`, `mConst_le` | both parts in full; with (10) and (11), Φ maps the band into itself | Lemmas 7 and 20 (for the mapping statement only) |

Add this row (after Lemma 18, or near Theorems 5 and 8):

| Paper result | Lean theorem | What is proved | Inputs not yet formalized |
|---|---|---|---|
| Bounds along a path (proofs of Theorems 5 and 8, Appendix B) | `PathBounds.mpc_bounds_of_one_le_gamma`, `PathBounds.mpc_bounds_of_gamma_le_one`, `PathBounds.pvIncome_le`, `PathBounds.humanWealth_le`, `PathBounds.humanWealth_two_state_le`, `PathBounds.mpc_log` | in full: m(r̲;t) ≤ m_r(t) ≤ m(r̄;t) when γ ≥ 1 and the reverse when γ ≤ 1; ∫_t^∞ e^{-R(t,s)} y(s) ds ≤ y₂ P(r̲;t) for 0 ≤ y ≤ y₂, and so 𝓗_r(t) ≤ y₂ P(r̲;t); m_r = ρ with log utility; all integrands integrable on (t, ∞) | none |

## 4. Modeling choices (for the README notes, if wanted)

* A rate path is `r : ℝ → ℝ` with `InBand r r̲ r̄ r∞ T`: measurable,
  `r̲ ≤ r ≤ r̄` almost everywhere on `[0,T]`, and `r = r∞` after `T`.
  `inBand_extend` shows every element of the band `𝒦 ⊆ L∞(0,T)` (an `Lp` class), extended by
  `r∞` after `T`, satisfies it.
* `θ(x) = (ρ - (1-γ)x)/γ` is `PathBounds.thetaCRRA ρ γ`, equal to `theta ρ ((1-γ)/γ)` of
  `Conditions.lean` (`thetaCRRA_eq_theta`).
* `m_r(t)` is `PathBounds.mpc θ r t`, defined by equation (3); `m(ϱ;t)` is
  `PathBounds.mRate θ ϱ r∞ T t`, the same formula for the constant path, equal to the closed
  form `mConst` when `θ(ϱ) ≠ 0` (`mRate_eq_mConst`).
* `P(ϱ;t)` is `PathBounds.Pint ϱ r∞ (T-t)`, the integral form of Section 4, valid for every
  `ϱ` (Theorems 5 and 8 allow `r̲ ≤ 0`); it equals the closed form `PV` when `ϱ ≠ 0`
  (`Pint_eq_PV`) and is the present value along the constant path (`pvUnit_constPath`).
* Human wealth is `PathBounds.humanWealth μ r y t = ∫ ω, ∫_{s>t} e^{-R(t,s)} y ω s ds dμ`, the
  expectation over households (or over the conditional law given `j(t) = j`, for `H_{j,r}`)
  of the present value of their income paths. The bound is proved path by path and passed
  through the expectation by monotonicity; `humanWealth_two_state_le` covers
  `π₁ H_{1,r} + π₂ H_{2,r}`.
* The combined theorems no longer need `0 ≤ m̲` (or `0 ≤ m̲'`), which `theorem5_pointwise` and
  `theorem8_pointwise` take as hypotheses.
* To feed `theorem4_band` from the household layer, Φ is to be defined on
  `Band.LinftyW (lebesgueOn T)` by `t ↦ phiAt B (mpc θ r̃ t) (M t) (C t) (Y t)` with `r̃` the
  extension of `r`; `theorem5_maps_band` / `theorem8_maps_band` then give the invariance
  `Set.MapsTo Φ 𝒦 𝒦`, since membership in `Band.bandW` is exactly the almost everywhere bound.
