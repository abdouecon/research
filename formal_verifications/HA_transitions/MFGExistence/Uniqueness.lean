import Mathlib

/-!
# Theorem 14 (uniqueness) and Theorem 17 (no ordered separation)

Rate paths are functions `ℝ → ℝ`; aggregate consumption is a map `Ccons` from rate
paths to functions of time. Intertemporal gross substitutes (Definition 12) is the
hypothesis of Theorem 14 and is stated exactly as in the paper. Lemma 13 enters as the
statement that equilibrium rate paths are continuous and clear the market at every date.
-/

namespace MFG

open Set intervalIntegral

/-- Cumulative return difference `φ = R¹ - R²`. -/
noncomputable def phiR (r1 r2 : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, (r1 s - r2 s)

/-- **Definition 12 (intertemporal gross substitutes).** For any two continuous rate paths
equal to `r∞` after `T`, and any `k ∈ [0,T)` at which `φ = R¹ - R²` attains its maximum over
`[0,T]`, `C_{r²}(k) ≤ C_{r¹}(k)`, with strict inequality unless `r¹ = r²` on `[0,T]`. -/
def IGS (Ccons : (ℝ → ℝ) → ℝ → ℝ) (T rinf : ℝ) : Prop :=
  ∀ r1 r2 : ℝ → ℝ, Continuous r1 → Continuous r2 →
    (∀ t > T, r1 t = rinf) → (∀ t > T, r2 t = rinf) →
    ∀ k ∈ Ico 0 T, IsMaxOn (phiR r1 r2) (Icc 0 T) k →
      Ccons r2 k ≤ Ccons r1 k ∧
      ((¬ ∀ t ∈ Icc 0 T, r1 t = r2 t) → Ccons r2 k < Ccons r1 k)

lemma hasDerivAt_phiR {r1 r2 : ℝ → ℝ} (h1 : Continuous r1) (h2 : Continuous r2) (k : ℝ) :
    HasDerivAt (phiR r1 r2) (r1 k - r2 k) k := by
  have hc : Continuous fun s => r1 s - r2 s := h1.sub h2
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- At a maximum of `φ` at `0` over `[0,T]`, `r¹(0) ≤ r²(0)`. -/
lemma rate_le_at_zero_of_max {r1 r2 : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h1 : Continuous r1) (h2 : Continuous r2) (hmax : IsMaxOn (phiR r1 r2) (Icc 0 T) 0) :
    r1 0 ≤ r2 0 := by
  by_contra h
  simp only [not_le] at h
  have hd := hasDerivAt_phiR h1 h2 0
  -- the right derivative is positive, so φ rises just after 0
  have hpos : 0 < r1 0 - r2 0 := by linarith
  have hlim := hd.hasDerivWithinAt (s := Ici 0)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hlim
  have hev : ∀ᶠ x in nhdsWithin 0 (Ici 0 \ {0}), 0 < slope (phiR r1 r2) 0 x :=
    hlim.eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ x in nhdsWithin 0 (Ici 0 \ {0}), x < T := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact Iio_mem_nhds hT
  have hne : (nhdsWithin (0:ℝ) (Ici 0 \ {0})).NeBot := by
    rw [show Ici (0:ℝ) \ {0} = Ioi 0 by ext x; simp [lt_iff_le_and_ne, eq_comm]]
    infer_instance
  obtain ⟨x, hx1, hx2, hx3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
  have hx0 : 0 < x := lt_of_le_of_ne hx3.1 (Ne.symm hx3.2)
  have hφ0 : phiR r1 r2 0 = 0 := by simp [phiR]
  rw [slope_def_field, hφ0, sub_zero, sub_zero] at hx1
  have : 0 < phiR r1 r2 x := by
    have := mul_pos hx1 hx0; rwa [div_mul_cancel₀ _ hx0.ne'] at this
  have hle := hmax (show x ∈ Icc 0 T from ⟨hx0.le, hx2.le⟩)
  simp only [mem_setOf_eq, hφ0] at hle
  linarith

/-- At a maximum of `φ` over `[0,T]` at a date `k ∈ [0,T)`, `r¹(k) ≤ r²(k)`. -/
lemma rate_le_of_max {r1 r2 : ℝ → ℝ} {T k : ℝ} (hT : 0 < T) (hk : k ∈ Ico 0 T)
    (h1 : Continuous r1) (h2 : Continuous r2) (hmax : IsMaxOn (phiR r1 r2) (Icc 0 T) k) :
    r1 k ≤ r2 k := by
  rcases eq_or_lt_of_le hk.1 with h0 | hpos
  · subst h0; exact rate_le_at_zero_of_max hT h1 h2 hmax
  · have hloc : IsLocalMax (phiR r1 r2) k :=
      hmax.isLocalMax (Icc_mem_nhds hpos hk.2)
    have := hloc.hasDerivAt_eq_zero (hasDerivAt_phiR h1 h2 k)
    linarith

/-- **Theorem 14 (uniqueness).** Under intertemporal gross substitutes, two equilibrium
rate paths that are continuous (Lemma 13), equal `r∞` after `T`, and clear the market,
`C_r(t) = Y(t) + r(t) B` on `[0,T]`, coincide on `[0,T]`. -/
theorem theorem14_uniqueness
    {Ccons : (ℝ → ℝ) → ℝ → ℝ} {Y : ℝ → ℝ} {T B rinf : ℝ} (hT : 0 < T) (hB : 0 < B)
    (igs : IGS Ccons T rinf)
    {r1 r2 : ℝ → ℝ} (lemma13_r1 : Continuous r1) (lemma13_r2 : Continuous r2)
    (hinf1 : ∀ t > T, r1 t = rinf) (hinf2 : ∀ t > T, r2 t = rinf)
    (clear1 : ∀ t ∈ Icc 0 T, Ccons r1 t = Y t + r1 t * B)
    (clear2 : ∀ t ∈ Icc 0 T, Ccons r2 t = Y t + r2 t * B) :
    ∀ t ∈ Icc 0 T, r1 t = r2 t := by
  by_contra hne
  have hcont : ∀ ra rb : ℝ → ℝ, Continuous ra → Continuous rb →
      ContinuousOn (phiR ra rb) (Icc 0 T) := fun ra rb ha hb =>
    (fun k => (hasDerivAt_phiR ha hb k).continuousAt) |> continuous_iff_continuousAt.mpr
      |>.continuousOn
  -- the contradiction once a maximizer `k ∈ [0,T)` of `φ` for `(ra, rb)` is found
  have key : ∀ ra rb : ℝ → ℝ, Continuous ra → Continuous rb →
      (∀ t > T, ra t = rinf) → (∀ t > T, rb t = rinf) →
      (∀ t ∈ Icc 0 T, Ccons ra t = Y t + ra t * B) →
      (∀ t ∈ Icc 0 T, Ccons rb t = Y t + rb t * B) →
      (¬ ∀ t ∈ Icc 0 T, ra t = rb t) →
      ∀ k ∈ Ico 0 T, IsMaxOn (phiR ra rb) (Icc 0 T) k → False := by
    intro ra rb ha hb hia hib ca cb hneab k hk hmax
    have hr := rate_le_of_max hT hk ha hb hmax
    have hkI : k ∈ Icc 0 T := ⟨hk.1, hk.2.le⟩
    have hstrict := (igs ra rb ha hb hia hib k hk hmax).2 hneab
    rw [ca k hkI, cb k hkI] at hstrict
    have := mul_le_mul_of_nonneg_right hr hB.le
    linarith
  obtain ⟨k, hkI, hkmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hT.le) (hcont r1 r2 lemma13_r1 lemma13_r2)
  rcases eq_or_lt_of_le hkI.2 with hkT | hkT
  · -- the maximum is at `T` only, or also earlier
    by_cases hearly : ∃ k' ∈ Ico 0 T, IsMaxOn (phiR r1 r2) (Icc 0 T) k'
    · obtain ⟨k', hk', hmax'⟩ := hearly
      exact key r1 r2 lemma13_r1 lemma13_r2 hinf1 hinf2 clear1 clear2 hne k' hk' hmax'
    · -- φ(T) > φ(0) = 0, so the minimum is at most 0 and is attained before `T`
      have hφ0 : phiR r1 r2 0 = 0 := by simp [phiR]
      have hT0 : phiR r1 r2 0 < phiR r1 r2 T := by
        have h0k : phiR r1 r2 0 ≤ phiR r1 r2 k := hkmax ⟨le_refl 0, hT.le⟩
        rcases h0k.lt_or_eq with h | h
        · rwa [hkT] at h
        · refine absurd ⟨0, ⟨le_refl 0, hT⟩, ?_⟩ hearly
          intro x hx
          have hx' : phiR r1 r2 x ≤ phiR r1 r2 k := hkmax hx
          show phiR r1 r2 x ≤ phiR r1 r2 0
          rw [h]; exact hx'
      obtain ⟨k', hk'I, hk'min⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr hT.le) (hcont r1 r2 lemma13_r1 lemma13_r2)
      have hk'T : k' < T := by
        rcases eq_or_lt_of_le hk'I.2 with h | h
        · have := hk'min (show (0:ℝ) ∈ Icc 0 T from ⟨le_refl 0, hT.le⟩)
          rw [h] at this; simp only [mem_setOf_eq] at this; linarith
        · exact h
      have hswap : ∀ t, phiR r2 r1 t = - phiR r1 r2 t := by
        intro t; unfold phiR
        rw [← intervalIntegral.integral_neg]; congr 1; ext s; ring
      have hmax' : IsMaxOn (phiR r2 r1) (Icc 0 T) k' := by
        intro x hx
        simp only [mem_setOf_eq, hswap]
        have := hk'min hx; simp only [mem_setOf_eq] at this; linarith
      exact key r2 r1 lemma13_r2 lemma13_r1 hinf2 hinf1 clear2 clear1
        (fun h => hne fun t ht => (h t ht).symm) k' ⟨hk'I.1, hk'T⟩ hmax'
  · exact key r1 r2 lemma13_r1 lemma13_r2 hinf1 hinf2 clear1 clear2 hne k ⟨hkI.1, hkT⟩ hkmax

/-- **Theorem 17, final step.** If two equilibrium rate paths are continuous (Lemma 13)
and coincide up to `t₀`, then market clearing at `t₀` and the conclusion of
Proposition 16 at `t₀` (consumption strictly lower in aggregate under the second path
unless the paths agree after `t₀`) force the paths to agree. -/
theorem theorem17_ordered
    {C1 C2 Y r1 r2 : ℝ → ℝ} {B t0 : ℝ}
    (lemma13 : r1 t0 = r2 t0)
    (clear1 : C1 t0 = Y t0 + r1 t0 * B) (clear2 : C2 t0 = Y t0 + r2 t0 * B)
    (paths_agree : Prop)
    (prop16 : ¬ paths_agree → C2 t0 < C1 t0) : paths_agree := by
  by_contra h
  have := prop16 h
  rw [clear1, clear2, lemma13] at this
  exact lt_irrefl _ this

end MFG
