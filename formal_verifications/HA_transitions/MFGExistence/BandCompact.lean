import MFGExistence.Existence
import MFGExistence.PathBounds

/-!
# The band is weak star compact (the compactness input of Theorem 4)

The proof of Theorem 4 applies the Schauder–Tychonoff theorem on the band
`𝒦(r̲, r̄) = {r ∈ L∞(0,T) : r̲ ≤ r ≤ r̄ a.e.}` with the weak star topology. This file builds that
setting and proves what `theorem4_existence` needs of it:

* `LinftyW μ` is `L∞(μ)` with the weak star topology `σ(L∞, L¹)`, the coarsest topology that
  makes every pairing `r ↦ ∫ r g` with `g ∈ L¹(μ)` continuous (Mathlib's `WeakBilin`). It is a
  topological vector space, locally convex because its topology is induced by linear
  functionals, and Hausdorff because the pairings separate points (`pairingₗ_injective`).
* The band is convex and nonempty (`convex_bandW`, `bandW_nonempty`).
* The band is compact (`isCompact_bandW`). The map `L∞ → (L¹)*` is a homeomorphism onto its
  image for the weak star topologies (`isInducing_toWeakDual`), the image of the band is the set
  of functionals with `r̲ ∫ g ≤ φ g ≤ r̄ ∫ g` for `g ≥ 0`, which is weak star closed, and the
  band is bounded in norm. Banach–Alaoglu (`WeakDual.isCompact_closedBall`, in Mathlib) then
  gives compactness. Identifying the image uses the duality `(L¹)* = L∞`, the cited axiom
  `L1_dual_surjective` in `MFGExistence/Standard.lean`.

`theorem4_band` is Theorem 4 with the band as the compact convex set, for `μ` the Lebesgue
measure on `[0,T]`, and `inBand_extend` shows that every element of the band, extended by `r∞`
after `T`, is a rate path to which the bounds of `MFGExistence/PathBounds.lean` apply.
-/

namespace MFG

namespace Band

open MeasureTheory Set Topology Filter

noncomputable section

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-! ### The pairing between `L∞` and `L¹` -/

/-- The pairing `⟨r, g⟩ = ∫ r g` of `r ∈ L∞(μ)` and `g ∈ L¹(μ)`, as the canonical continuous
linear map `L∞(μ) → L¹(μ)*` of Mathlib. -/
def pairing : Lp ℝ ⊤ μ →L[ℝ] Lp ℝ 1 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ⊤ 1

/-- The pairing as a bilinear map, which defines the weak star topology. -/
def pairingₗ : Lp ℝ ⊤ μ →ₗ[ℝ] Lp ℝ 1 μ →ₗ[ℝ] ℝ :=
  ContinuousLinearMap.toLinearMap₁₂ (pairing μ)

variable {μ}

lemma pairing_apply (f : Lp ℝ ⊤ μ) (g : Lp ℝ 1 μ) : pairing μ f g = ∫ x, f x * g x ∂μ := by
  rw [pairing, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

lemma pairingₗ_apply (f : Lp ℝ ⊤ μ) (g : Lp ℝ 1 μ) :
    pairingₗ μ f g = ∫ x, f x * g x ∂μ :=
  pairing_apply f g

lemma integrable_mul (f : Lp ℝ ⊤ μ) (g : Lp ℝ 1 μ) : Integrable (fun x => f x * g x) μ :=
  (L1.integrable_coeFn ((ContinuousLinearMap.mul ℝ ℝ).holder 1 f g)).congr
    ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder f g)

lemma integrable_Linfty [IsFiniteMeasure μ] (f : Lp ℝ ⊤ μ) : Integrable (fun x => f x) μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent le_top)

variable (μ)

/-- The pairings separate points of `L∞(μ)`: if `∫ r g = 0` for every `g ∈ L¹(μ)`, then
`r = 0` (test with `g = r`). -/
theorem pairingₗ_injective [IsFiniteMeasure μ] : Function.Injective (pairingₗ μ) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have h1 : MemLp (fun x => f x) 1 μ := (Lp.memLp f).mono_exponent le_top
  have h0 := LinearMap.congr_fun hf (h1.toLp _)
  rw [pairingₗ_apply, LinearMap.zero_apply] at h0
  have hcongr : ∫ x, f x * (h1.toLp _) x ∂μ = ∫ x, f x * f x ∂μ :=
    integral_congr_ae (by filter_upwards [h1.coeFn_toLp] with x hx; rw [hx])
  rw [hcongr] at h0
  have hint : Integrable (fun x => f x * f x) μ :=
    (integrable_mul f (h1.toLp _)).congr (by filter_upwards [h1.coeFn_toLp] with x hx; rw [hx])
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x)) hint).mp h0
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hzero] with x hx
  exact mul_self_eq_zero.mp hx

/-! ### `L∞` with the weak star topology -/

/-- `L∞(μ)` with the weak star topology `σ(L∞, L¹)`. -/
abbrev LinftyW : Type _ := WeakBilin (pairingₗ μ)

instance [IsFiniteMeasure μ] : T2Space (LinftyW μ) :=
  (WeakBilin.isEmbedding (pairingₗ_injective μ)).t2Space

/-- The identification of `L∞(μ)` with its weak star version. -/
def ofW : LinftyW μ ≃ₗ[ℝ] Lp ℝ ⊤ μ := LinearEquiv.refl ℝ (Lp ℝ ⊤ μ)

/-- The canonical map `L∞(μ) → L¹(μ)*`, into the dual with its weak star topology. -/
def toWeakDual (f : LinftyW μ) : WeakDual ℝ (Lp ℝ 1 μ) :=
  StrongDual.toWeakDual (pairing μ (ofW μ f))

lemma toWeakDual_apply (f : LinftyW μ) (g : Lp ℝ 1 μ) :
    toWeakDual μ f g = ∫ x, ofW μ f x * g x ∂μ :=
  pairing_apply _ g

/-- The weak star topology of `L∞` is the one induced from the weak star topology of the
dual of `L¹`. -/
theorem isInducing_toWeakDual [IsFiniteMeasure μ] : IsInducing (toWeakDual μ) := by
  have hWD : IsInducing (fun (φ : WeakDual ℝ (Lp ℝ 1 μ)) (g : Lp ℝ 1 μ) => φ g) :=
    (WeakBilin.isEmbedding (B := topDualPairing ℝ (Lp ℝ 1 μ))
      ContinuousLinearMap.coe_injective).isInducing
  have hW : IsInducing (fun (f : LinftyW μ) (g : Lp ℝ 1 μ) => pairingₗ μ f g) :=
    (WeakBilin.isEmbedding (pairingₗ_injective μ)).isInducing
  exact (hWD.of_comp_iff).mp hW

/-! ### The band -/

/-- The band `𝒦(r̲, r̄) = {r ∈ L∞ : r̲ ≤ r ≤ r̄ a.e.}`. -/
def band (lo hi : ℝ) : Set (Lp ℝ ⊤ μ) := {f | ∀ᵐ x ∂μ, lo ≤ f x ∧ f x ≤ hi}

/-- The band as a subset of `L∞` with the weak star topology. -/
def bandW (lo hi : ℝ) : Set (LinftyW μ) := ofW μ ⁻¹' band μ lo hi

lemma mem_bandW {lo hi : ℝ} {f : LinftyW μ} :
    f ∈ bandW μ lo hi ↔ ∀ᵐ x ∂μ, lo ≤ ofW μ f x ∧ ofW μ f x ≤ hi := Iff.rfl

/-- The band is convex. -/
theorem convex_bandW (lo hi : ℝ) : Convex ℝ (bandW μ lo hi) := by
  intro f hf g hg a b ha hb hab
  rw [mem_bandW] at hf hg ⊢
  rw [map_add, map_smul, map_smul]
  filter_upwards [hf, hg, Lp.coeFn_add (a • ofW μ f) (b • ofW μ g),
    Lp.coeFn_smul a (ofW μ f), Lp.coeFn_smul b (ofW μ g)] with x hfx hgx hadd hsa hsb
  rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hfx.1 ha
  have h2 := mul_le_mul_of_nonneg_left hgx.1 hb
  have h3 := mul_le_mul_of_nonneg_left hfx.2 ha
  have h4 := mul_le_mul_of_nonneg_left hgx.2 hb
  constructor
  · calc lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ofW μ f x + b * ofW μ g x := by linarith
  · calc a * ofW μ f x + b * ofW μ g x ≤ a * hi + b * hi := by linarith
      _ = hi := by rw [← add_mul, hab, one_mul]

/-- The band is nonempty when `r̲ ≤ r̄`: it contains the constant path `r̲`. -/
theorem bandW_nonempty [IsFiniteMeasure μ] {lo hi : ℝ} (h : lo ≤ hi) :
    (bandW μ lo hi).Nonempty := by
  refine ⟨(ofW μ).symm (Lp.const ⊤ μ lo), ?_⟩
  rw [mem_bandW, LinearEquiv.apply_symm_apply]
  filter_upwards [Lp.coeFn_const ⊤ μ lo] with x hx
  rw [hx]
  exact ⟨le_rfl, h⟩

/-- The pairing with an element of the band has norm at most `|r̲| + |r̄|`. -/
lemma norm_pairing_le {lo hi : ℝ} {f : Lp ℝ ⊤ μ} (hf : f ∈ band μ lo hi) :
    ‖pairing μ f‖ ≤ |lo| + |hi| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun g => ?_)
  rw [pairing_apply, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine le_trans (norm_integral_le_integral_norm _) (integral_mono_ae (integrable_mul f g).norm
    ((L1.integrable_coeFn g).norm.const_mul _) ?_)
  filter_upwards [hf] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (by rw [Real.norm_eq_abs]; exact PathBounds.abs_le_of_between hx.1 hx.2) (norm_nonneg _)

/-- The image of the band in the weak star dual of `L¹`: the functionals with
`r̲ ∫ g ≤ φ g ≤ r̄ ∫ g` for every `g ≥ 0`. -/
def bandDual (lo hi : ℝ) : Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
  {φ | ∀ g : Lp ℝ 1 μ, (∀ᵐ x ∂μ, 0 ≤ g x) →
    lo * ∫ x, g x ∂μ ≤ φ g ∧ φ g ≤ hi * ∫ x, g x ∂μ}

theorem isClosed_bandDual (lo hi : ℝ) : IsClosed (bandDual μ lo hi) := by
  have : bandDual μ lo hi = ⋂ g : Lp ℝ 1 μ, ⋂ (_ : ∀ᵐ x ∂μ, 0 ≤ g x),
      ({φ | lo * ∫ x, g x ∂μ ≤ φ g} ∩ {φ | φ g ≤ hi * ∫ x, g x ∂μ}) := by
    ext φ
    simp only [bandDual, mem_ofPred_eq, mem_iInter, mem_inter_iff]
  rw [this]
  exact isClosed_iInter fun g => isClosed_iInter fun _ =>
    (isClosed_le continuous_const (WeakDual.eval_continuous g)).inter
      (isClosed_le (WeakDual.eval_continuous g) continuous_const)

/-- The set integral of `f ∈ L∞` over a set `s` of finite measure is its pairing with the
indicator of `s`. -/
lemma pairing_indicator (f : Lp ℝ ⊤ μ) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    pairing μ f (indicatorConstLp 1 hs hμs (1 : ℝ)) = ∫ x in s, f x ∂μ := by
  rw [pairing_apply, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs) (c := (1 : ℝ))]
    with x hx
  rw [hx, ← indicator_mul_right]
  simp only [mul_one]

/-- The image of the band is `bandDual`. The inclusion `⊇` uses the duality `(L¹)* = L∞`. -/
theorem image_bandW [IsFiniteMeasure μ] (lo hi : ℝ) :
    toWeakDual μ '' bandW μ lo hi = bandDual μ lo hi := by
  ext φ
  constructor
  · rintro ⟨f, hf, rfl⟩ g hg
    rw [mem_bandW] at hf
    rw [toWeakDual_apply, ← integral_const_mul, ← integral_const_mul]
    constructor
    · refine integral_mono_ae ((L1.integrable_coeFn g).const_mul lo) (integrable_mul _ g) ?_
      filter_upwards [hf, hg] with x hfx hgx
      exact mul_le_mul_of_nonneg_right hfx.1 hgx
    · refine integral_mono_ae (integrable_mul _ g) ((L1.integrable_coeFn g).const_mul hi) ?_
      filter_upwards [hf, hg] with x hfx hgx
      exact mul_le_mul_of_nonneg_right hfx.2 hgx
  · intro hφ
    obtain ⟨f, hf⟩ := L1_dual_surjective μ (WeakDual.toStrongDual φ)
    have hrep : ∀ g : Lp ℝ 1 μ, φ g = pairing μ f g := fun g => by
      rw [pairing_apply, ← hf g]; rfl
    -- `f` lies in the band: test `φ` against indicators of sets of finite measure
    have hset : ∀ s, MeasurableSet s → μ s < ⊤ →
        lo * μ.real s ≤ ∫ x in s, f x ∂μ ∧ ∫ x in s, f x ∂μ ≤ hi * μ.real s := by
      intro s hs hμs
      have hpos : ∀ᵐ x ∂μ, 0 ≤ (indicatorConstLp 1 hs hμs.ne (1 : ℝ)) x := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs.ne)
          (c := (1 : ℝ))] with x hx
        rw [hx]
        exact indicator_nonneg (fun _ _ => zero_le_one) x
      have h := hφ _ hpos
      rw [hrep, pairing_indicator μ f hs hμs.ne, integral_indicatorConstLp, smul_eq_mul,
        mul_one] at h
      exact h
    have hint := integrable_Linfty f
    have hlo : (fun _ => lo) ≤ᵐ[μ] fun x => f x := by
      refine ae_le_of_forall_setIntegral_le (integrable_const lo) hint (fun s hs hμs => ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact (hset s hs hμs).1
    have hhi : (fun x => f x) ≤ᵐ[μ] fun _ => hi := by
      refine ae_le_of_forall_setIntegral_le hint (integrable_const hi) (fun s hs hμs => ?_)
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact (hset s hs hμs).2
    refine ⟨(ofW μ).symm f, ?_, ?_⟩
    · rw [mem_bandW, LinearEquiv.apply_symm_apply]
      filter_upwards [hlo, hhi] with x h1 h2 using ⟨h1, h2⟩
    · refine DFunLike.ext _ _ (fun g => ?_)
      rw [toWeakDual_apply, LinearEquiv.apply_symm_apply, ← pairing_apply, ← hrep]

/-- **The band is weak star compact** (Banach–Alaoglu with `(L¹)* = L∞`). -/
theorem isCompact_bandW [IsFiniteMeasure μ] (lo hi : ℝ) : IsCompact (bandW μ lo hi) := by
  rw [(isInducing_toWeakDual μ).isCompact_iff, image_bandW]
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (Lp ℝ 1 μ))
    (|lo| + |hi|)).of_isClosed_subset (isClosed_bandDual μ lo hi) ?_
  rw [← image_bandW]
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_preimage, mem_closedBall_zero_iff]
  exact norm_pairing_le μ hf

end

end Band

open Band

/-! ### Theorem 4 on the band -/

/-- The Lebesgue measure on `[0,T]`, for which `L∞(0,T)` is `Lp ℝ ⊤ (lebesgueOn T)`. -/
noncomputable abbrev lebesgueOn (T : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 T)

/-- **Theorem 4 on the band `𝒦(r̲, r̄) ⊆ L∞(0,T)` with the weak star topology.** If `r̲ ≤ r̄`,
`Φ` is weak star continuous on the band (Lemma 21) and maps it into itself, and every fixed point
in the band is an equilibrium (Lemma 18), then an equilibrium exists in the band. Compactness,
convexity, nonemptiness, local convexity and the Hausdorff property are proved here. -/
theorem theorem4_band {T lo hi : ℝ} (hlohi : lo ≤ hi)
    {Φ : LinftyW (lebesgueOn T) → LinftyW (lebesgueOn T)}
    (lemma21 : ContinuousOn Φ (bandW (lebesgueOn T) lo hi))
    (invariant : Set.MapsTo Φ (bandW (lebesgueOn T) lo hi) (bandW (lebesgueOn T) lo hi))
    {IsEquilibrium : LinftyW (lebesgueOn T) → Prop}
    (lemma18 : ∀ r ∈ bandW (lebesgueOn T) lo hi, Φ r = r → IsEquilibrium r) :
    ∃ r ∈ bandW (lebesgueOn T) lo hi, IsEquilibrium r :=
  theorem4_existence (isCompact_bandW _ lo hi) (convex_bandW _ lo hi) (bandW_nonempty _ hlohi)
    lemma21 invariant lemma18

/-- Every element of the band, extended by `r∞` after `T`, is a rate path in the band in the
sense of `MFGExistence/PathBounds.lean`, so the bounds on the propensity and human wealth
apply to it. -/
theorem inBand_extend {T lo hi rinf : ℝ} {f : MeasureTheory.Lp ℝ ⊤ (lebesgueOn T)}
    (hf : f ∈ band (lebesgueOn T) lo hi) :
    PathBounds.InBand (fun s => if s ≤ T then f s else rinf) lo hi rinf T where
  measurable := Measurable.ite measurableSet_Iic (MeasureTheory.Lp.stronglyMeasurable f).measurable
    measurable_const
  band := by
    filter_upwards [hf, MeasureTheory.ae_restrict_mem measurableSet_Icc] with s hs hsI
    simp only [hsI.2, ↓reduceIte]
    exact hs
  tail := fun s hs => by simp only [not_le.mpr hs, ↓reduceIte]

end MFG
