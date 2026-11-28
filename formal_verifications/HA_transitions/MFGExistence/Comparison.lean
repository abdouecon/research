import MFGExistence.ComparisonPen

/-!
# Theorem 23 (comparison) and Corollary 24 (uniqueness)
-/

namespace MFG.Comparison

open Set Real

variable (S : Setup)

/-- The auxiliary function `Ψ_j` of Step 1 of the proof of Theorem 23. -/
noncomputable def Setup.Psi (U W : Bool → ℝ × ℝ → ℝ) (ε δ β : ℝ) (j : Bool)
    (pq : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  U j pq.1 - W j pq.2 - S.pen1 ε δ β pq.2 pq.1

lemma Setup.Psi_eq (U W : Bool → ℝ × ℝ → ℝ) (ε δ β : ℝ) (j : Bool) (p q : ℝ × ℝ) :
    S.Psi U W ε δ β j (p, q) =
      U j p - W j q + pen2 ε δ p q - β * exp (S.Γ * (S.T - p.2)) * S.ψ p.1 := by
  simp only [Setup.Psi, Setup.pen1, pen2]; ring

/-- Two families of functions continuous on a compact set are bounded there. -/
lemma bound_pair {K : Set (ℝ × ℝ)} (hK : IsCompact K) {U W : Bool → ℝ × ℝ → ℝ}
    (hU : ∀ j, ContinuousOn (U j) K) (hW : ∀ j, ContinuousOn (W j) K) :
    ∃ M, 0 ≤ M ∧ ∀ j, ∀ p ∈ K, |U j p| ≤ M ∧ |W j p| ≤ M := by
  obtain ⟨M1, h1⟩ := hK.exists_bound_of_continuousOn (hU true)
  obtain ⟨M2, h2⟩ := hK.exists_bound_of_continuousOn (hU false)
  obtain ⟨M3, h3⟩ := hK.exists_bound_of_continuousOn (hW true)
  obtain ⟨M4, h4⟩ := hK.exists_bound_of_continuousOn (hW false)
  refine ⟨max (max M1 M2) (max (max M3 M4) 0), by simp, fun j p hp => ?_⟩
  have a1 := h1 p hp; have a2 := h2 p hp; have a3 := h3 p hp; have a4 := h4 p hp
  simp only [Real.norm_eq_abs] at a1 a2 a3 a4
  cases j <;> constructor <;> simp only [le_max_iff] <;> tauto

/-- Two families of functions continuous on a compact set are uniformly continuous there. -/
lemma uc_pair {K : Set (ℝ × ℝ)} (hK : IsCompact K) {U W : Bool → ℝ × ℝ → ℝ}
    (hU : ∀ j, ContinuousOn (U j) K) (hW : ∀ j, ContinuousOn (W j) K) :
    ∀ τ > 0, ∃ η > 0, ∀ j, ∀ p ∈ K, ∀ q ∈ K, dist p q < η →
      |U j p - U j q| < τ ∧ |W j p - W j q| < τ := by
  intro τ hτ
  have get : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f K →
      ∃ η > 0, ∀ p ∈ K, ∀ q ∈ K, dist p q < η → |f p - f q| < τ := by
    intro f hf
    obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hf) τ hτ
    exact ⟨η, hη, fun p hp q hq hd => by simpa [Real.dist_eq] using h p hp q hq hd⟩
  obtain ⟨η1, hη1, h1⟩ := get _ (hU true)
  obtain ⟨η2, hη2, h2⟩ := get _ (hU false)
  obtain ⟨η3, hη3, h3⟩ := get _ (hW true)
  obtain ⟨η4, hη4, h4⟩ := get _ (hW false)
  refine ⟨min (min η1 η2) (min η3 η4), by positivity, fun j p hp q hq hd => ?_⟩
  have d1 : dist p q < η1 := lt_of_lt_of_le hd (le_trans (min_le_left _ _) (min_le_left _ _))
  have d2 : dist p q < η2 := lt_of_lt_of_le hd (le_trans (min_le_left _ _) (min_le_right _ _))
  have d3 : dist p q < η3 := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_left _ _))
  have d4 : dist p q < η4 := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_right _ _))
  cases j
  · exact ⟨h2 p hp q hq d2, h4 p hp q hq d4⟩
  · exact ⟨h1 p hp q hq d1, h3 p hp q hq d3⟩

lemma mem_Q {x t : ℝ} : (x, t) ∈ S.Q ↔ t ∈ Icc 0 S.T ∧ S.g t ≤ x := Iff.rfl

set_option maxHeartbeats 4000000 in
/-- **Theorem 23 (comparison).** A subsolution and a supersolution of (17) that grow less than
linearly in wealth and are ordered at the terminal date are ordered on all of `𝒬`. -/
theorem Setup.comparison {U W : Bool → ℝ × ℝ → ℝ} (hU : S.IsSub U) (hW : S.IsSuper W)
    (gU : S.Growth U) (gW : S.Growth W)
    (hTerm : ∀ j, ∀ p ∈ S.Q, p.2 = S.T → U j p ≤ W j p) :
    ∀ j, ∀ p ∈ S.Q, U j p ≤ W j p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, p0, hp0, hlt⟩ := hcon
  obtain ⟨C1, ϑ1, hC1, hϑ10, hϑ11, hgU⟩ := gU
  obtain ⟨C2, ϑ2, hC2, hϑ20, hϑ21, hgW⟩ := gW
  set Δ := U j0 p0 - W j0 p0 with hΔ
  have hΔpos : 0 < Δ := by rw [hΔ]; linarith
  have hψ0 : 1 ≤ S.ψ p0.1 := by have := S.x_add_ν_nonneg hp0; unfold Setup.ψ; linarith
  have hEΓT : 0 < exp (S.Γ * S.T) := exp_pos _
  obtain ⟨β, hβ⟩ : ∃ β, β = Δ / (8 * exp (S.Γ * S.T) * S.ψ p0.1) := ⟨_, rfl⟩
  have hβpos : 0 < β := by rw [hβ]; apply div_pos hΔpos; positivity
  obtain ⟨Yb, Db, hbound⟩ := superlevel_bound hC1 hC2 hϑ10 hϑ11 hϑ20 hϑ21 hβpos
  set Xx := Yb - S.ν with hXx
  set Xz := Yb + 1 + Db - S.ν with hXz
  set Xb := max (max Xx Xz) p0.1 + 1 with hXb
  have hXxb : Xx + 1 ≤ Xb := by rw [hXb]; have := le_max_left (max Xx Xz) p0.1; have := le_max_left Xx Xz; linarith
  have hXzb : Xz ≤ Xb := by rw [hXb]; have := le_max_left (max Xx Xz) p0.1; have := le_max_right Xx Xz; linarith
  have hX0b : p0.1 + 1 ≤ Xb := by rw [hXb]; have := le_max_right (max Xx Xz) p0.1; linarith
  set Kb := S.Q ∩ {p | p.1 ≤ Xb} with hKbdef
  have hKb : IsCompact Kb := S.isCompact_Q_le Xb
  have hUK : ∀ j, ContinuousOn (U j) Kb := fun j => (hU.1 j).mono inter_subset_left
  have hWK : ∀ j, ContinuousOn (W j) Kb := fun j => (hW.1 j).mono inter_subset_left
  obtain ⟨M, hM0, hM⟩ := bound_pair hKb hUK hWK
  set A := 2 * M + 1 with hA
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  obtain ⟨η0, hη0, hUC⟩ := uc_pair hKb hUK hWK (min (1 / 16) (Δ / 8)) (by positivity)
  have hUC' : ∀ j, ∀ p ∈ Kb, ∀ q ∈ Kb, dist p q < η0 →
      |U j p - U j q| < Δ / 8 ∧ |W j p - W j q| < Δ / 8 ∧ |W j p - W j q| < 1 / 16 := by
    intro j p hp q hq hd
    obtain ⟨h1, h2⟩ := hUC j p hp q hq hd
    exact ⟨lt_of_lt_of_le h1 (min_le_right _ _), lt_of_lt_of_le h2 (min_le_right _ _),
      lt_of_lt_of_le h2 (min_le_left _ _)⟩
  -- the choice of ε
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = min 1 (η0 / (2 * A + 2)) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hεdef]; exact lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := by rw [hεdef]; exact min_le_left _ _
  have hεη : (2 * A + 2) * ε ≤ η0 := by
    have := min_le_right 1 (η0 / (2 * A + 2)); rw [← hεdef, le_div_iff₀ (by linarith)] at this
    linarith
  have hεA : A * ε < η0 := by nlinarith
  have hε2 : 2 * ε < η0 := by nlinarith
  -- the choice of δ
  set L := S.rhat * exp (S.rhat * S.T) with hL
  have hL0 : 0 ≤ L := mul_nonneg S.hrhat (exp_pos _).le
  set Lg := S.ν * S.rhat with hLg
  have hLg0 : 0 ≤ Lg := mul_nonneg S.ν_nonneg S.hrhat
  have hyb0 : 0 ≤ S.ybar := le_trans (S.hy0 true) (S.hyb true)
  set em := exp (-(S.rhat * S.T)) with hem
  have hem0 : 0 < em := exp_pos _
  have hem1 : em ≤ 1 := exp_le_one_iff.mpr (by nlinarith [S.hrhat, S.hT])
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min (ε / (4 * (Lg * A + 1))) (min (η0 / (2 * (A + 1)))
    (β * ε * em / (8 * (S.ybar + 1) * A * A * (L + 1)))) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδdef]
    refine lt_min (by positivity) (lt_min (by positivity) ?_)
    apply div_pos (by positivity); positivity
  have hδ1 : (4 * (Lg * A + 1)) * δ ≤ ε := by
    have := min_le_left (ε / (4 * (Lg * A + 1))) (min (η0 / (2 * (A + 1)))
      (β * ε * em / (8 * (S.ybar + 1) * A * A * (L + 1))))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this; linarith
  have hδ2 : (2 * (A + 1)) * δ ≤ η0 := by
    have := le_trans (min_le_right (ε / (4 * (Lg * A + 1))) _) (min_le_left (η0 / (2 * (A + 1)))
      (β * ε * em / (8 * (S.ybar + 1) * A * A * (L + 1))))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this; linarith
  have hδ3 : (8 * (S.ybar + 1) * A * A * (L + 1)) * δ ≤ β * ε * em := by
    have := le_trans (min_le_right (ε / (4 * (Lg * A + 1))) _) (min_le_right (η0 / (2 * (A + 1)))
      (β * ε * em / (8 * (S.ybar + 1) * A * A * (L + 1))))
    rw [← hδdef, le_div_iff₀ (by positivity)] at this; linarith
  have hAδ : A * δ < η0 := by nlinarith
  -- Step 1: nonnegative values of Ψ lie in a bounded set
  have inbox : ∀ j, ∀ p ∈ S.Q, ∀ q ∈ S.Q, 0 ≤ S.Psi U W ε δ β j (p, q) →
      p.1 ≤ Xx ∧ q.1 ≤ Xz := by
    intro j p hp q hq hpsi
    have hy := S.x_add_ν_nonneg hp
    have hw := S.x_add_ν_nonneg hq
    have hE : 1 ≤ exp (S.Γ * (S.T - p.2)) :=
      one_le_exp (mul_nonneg S.Γ_pos.le (by linarith [hp.1.2]))
    have hUb := le_trans (le_abs_self _) (hgU j p hp)
    have hWb := le_trans (neg_le_abs _) (hgW j q hq)
    simp only [Setup.Psi, Setup.pen1] at hpsi
    have hψp : 1 + (p.1 + S.ν) = S.ψ p.1 := by unfold Setup.ψ; ring
    have h1 : β * S.ψ p.1 ≤ β * exp (S.Γ * (S.T - p.2)) * S.ψ p.1 := by
      have : 0 ≤ β * S.ψ p.1 := mul_nonneg hβpos.le (by unfold Setup.ψ; linarith)
      nlinarith
    have key : β * (1 + (p.1 + S.ν)) + (((q.1 + S.ν) - (p.1 + S.ν) - ε) / ε) ^ 2 ≤
        C1 * (1 + (p.1 + S.ν) ^ ϑ1) + C2 * (1 + (q.1 + S.ν) ^ ϑ2) := by
      have e : (q.1 + S.ν) - (p.1 + S.ν) - ε = q.1 - p.1 - ε := by ring
      rw [e, hψp]; nlinarith [sq_nonneg ((p.2 - q.2) / δ)]
    obtain ⟨h1', h2'⟩ := hbound _ _ ε hy hw hεpos hε1 key
    constructor
    · rw [hXx]; linarith
    · rw [hXz]; linarith
  -- the point used to start the argument
  set p0' : ℝ × ℝ := (p0.1 + ε, p0.2) with hp0'
  have hp0'Q : p0' ∈ S.Q := ⟨hp0.1, by show S.g p0.2 ≤ p0.1 + ε; linarith [hp0.2]⟩
  have hp0K : p0 ∈ Kb := ⟨hp0, by show p0.1 ≤ Xb; linarith⟩
  have hp0'K : p0' ∈ Kb := ⟨hp0'Q, by show p0.1 + ε ≤ Xb; linarith⟩
  have hstart : Δ / 2 ≤ S.Psi U W ε δ β j0 (p0, p0') := by
    have hd : dist p0' p0 < η0 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp0']
      simp only [add_sub_cancel_left, sub_self, abs_zero]
      rw [abs_of_pos hεpos]; exact max_lt (by linarith) hη0
    have hW0 := (hUC' j0 p0' hp0'K p0 hp0K hd).2.1
    have hEt : exp (S.Γ * (S.T - p0.2)) ≤ exp (S.Γ * S.T) :=
      exp_le_exp.mpr (by nlinarith [S.Γ_pos, hp0.1.1])
    have hpen : β * exp (S.Γ * (S.T - p0.2)) * S.ψ p0.1 ≤ Δ / 8 := by
      have : β * exp (S.Γ * S.T) * S.ψ p0.1 = Δ / 8 := by rw [hβ]; field_simp
      have h3 : β * exp (S.Γ * (S.T - p0.2)) * S.ψ p0.1 ≤ β * exp (S.Γ * S.T) * S.ψ p0.1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEt hβpos.le) (by linarith)
      linarith
    simp only [Setup.Psi, Setup.pen1, hp0']
    have e : (p0.1 + ε - p0.1 - ε) / ε = 0 := by
      rw [show p0.1 + ε - p0.1 - ε = 0 by ring, zero_div]
    rw [e, sub_self, zero_div]
    rw [abs_lt] at hW0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [hΔ] at hpen ⊢
    linarith [hW0.1, hW0.2]
  -- the maximization domain
  set Dm := (S.Q ∩ {p | p.1 ≤ Xx}) ×ˢ (S.Q ∩ {q | q.1 ≤ Xz}) with hDm
  have hDmc : IsCompact Dm := (S.isCompact_Q_le Xx).prod (S.isCompact_Q_le Xz)
  have hstartD : (p0, p0') ∈ Dm := by
    have := inbox j0 p0 hp0 p0' hp0'Q (le_trans (by positivity) hstart)
    exact ⟨⟨hp0, this.1⟩, ⟨hp0'Q, this.2⟩⟩
  have hPsicont : ∀ j, ContinuousOn (S.Psi U W ε δ β j) Dm := by
    intro j
    have hpen : Continuous fun pq : (ℝ × ℝ) × (ℝ × ℝ) => S.pen1 ε δ β pq.2 pq.1 := by
      unfold Setup.pen1 Setup.ψ; fun_prop
    have hu : ContinuousOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => U j pq.1) Dm :=
      (hU.1 j).comp continuous_fst.continuousOn (fun pq h => h.1.1)
    have hw : ContinuousOn (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => W j pq.2) Dm :=
      (hW.1 j).comp continuous_snd.continuousOn (fun pq h => h.2.1)
    exact (hu.sub hw).sub hpen.continuousOn
  -- Steps 2 to 5, at a maximizer
  have final : ∀ j : Bool, ∀ pq ∈ Dm, (∀ pq' ∈ Dm, S.Psi U W ε δ β j pq' ≤ S.Psi U W ε δ β j pq) →
      (∀ pq' ∈ Dm, S.Psi U W ε δ β (!j) pq' ≤ S.Psi U W ε δ β j pq) →
      Δ / 2 ≤ S.Psi U W ε δ β j pq → False := by
    intro j pq hpqD hmax hmax' hval
    obtain ⟨⟨x, t⟩, ⟨z, s⟩⟩ := pq
    obtain ⟨⟨hpQ, hxX⟩, ⟨hqQ, hzX⟩⟩ := hpqD
    simp only [mem_setOf_eq] at hxX hzX
    have hpK : (x, t) ∈ Kb := ⟨hpQ, by show x ≤ Xb; linarith⟩
    have hqK : (z, s) ∈ Kb := ⟨hqQ, by show z ≤ Xb; linarith⟩
    -- global maximality over 𝒬 × 𝒬
    have hglob : ∀ p ∈ S.Q, ∀ q ∈ S.Q,
        S.Psi U W ε δ β j (p, q) ≤ S.Psi U W ε δ β j ((x, t), (z, s)) := by
      intro p hp q hq
      by_cases h0 : 0 ≤ S.Psi U W ε δ β j (p, q)
      · have := inbox j p hp q hq h0
        exact hmax (p, q) ⟨⟨hp, this.1⟩, ⟨hq, this.2⟩⟩
      · push Not at h0; linarith
    obtain ⟨d, hd⟩ : ∃ d, d = z - x - ε := ⟨_, rfl⟩
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = t - s := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = exp (S.Γ * (S.T - t)) := ⟨_, rfl⟩
    have hE1 : 1 ≤ E := by rw [hE]; exact one_le_exp (mul_nonneg S.Γ_pos.le (by linarith [hpQ.1.2]))
    have hψ1 : 1 ≤ S.ψ x := by
      have := S.x_add_ν_nonneg hpQ; unfold Setup.ψ; simp only at this; linarith
    have hval' := hval
    simp only [Setup.Psi, Setup.pen1] at hval'
    rw [← hd, ← hτ, ← hE] at hval'
    have hβEψ : 0 ≤ β * E * S.ψ x := by positivity
    have hsq1 := sq_nonneg (d / ε)
    have hsq2 := sq_nonneg (τ / δ)
    have hUWlow : Δ / 2 + (d / ε) ^ 2 + (τ / δ) ^ 2 ≤ U j (x, t) - W j (z, s) := by linarith
    have hUWup : U j (x, t) - W j (z, s) ≤ 2 * M := by
      have h1 := (hM j (x, t) hpK).1; have h2 := (hM j (z, s) hqK).2
      rw [abs_le] at h1 h2; linarith
    have hτA : |τ| ≤ A * δ := by
      have : (τ / δ) ^ 2 ≤ 2 * M := by linarith
      have h := abs_le_of_sq_le this
      rw [abs_div, abs_of_pos hδpos, div_le_iff₀ hδpos] at h
      rw [hA]; linarith
    have hdA : |d| ≤ A * ε := by
      have : (d / ε) ^ 2 ≤ 2 * M := by linarith
      have h := abs_le_of_sq_le this
      rw [abs_div, abs_of_pos hεpos, div_le_iff₀ hεpos] at h
      rw [hA]; linarith
    -- Step 2: localization
    have hg : |S.g t - S.g s| ≤ ε / 4 := by
      have h := S.g_lip hpQ.1 hqQ.1
      rw [← hLg, ← hτ] at h
      have h2 : Lg * |τ| ≤ Lg * (A * δ) := mul_le_mul_of_nonneg_left hτA hLg0
      have h3 : 0 ≤ Lg * A * δ := by positivity
      linarith
    rw [abs_le] at hg
    have hgt := hpQ.2
    simp only at hgt
    have hp'Q : (x + ε, s) ∈ S.Q := ⟨hqQ.1, by show S.g s ≤ x + ε; linarith⟩
    have hp'K : (x + ε, s) ∈ Kb := ⟨hp'Q, by show x + ε ≤ Xb; linarith⟩
    have hd4 : |d| < ε / 4 := by
      have hm := hglob (x, t) hpQ (x + ε, s) hp'Q
      simp only [Setup.Psi, Setup.pen1] at hm
      have e : (x + ε - x - ε) / ε = 0 := by
        rw [show x + ε - x - ε = 0 by ring, zero_div]
      rw [e, ← hd, ← hτ, ← hE] at hm
      have hsq : (d / ε) ^ 2 ≤ W j (x + ε, s) - W j (z, s) := by
        have : (0:ℝ) ^ 2 = 0 := by norm_num
        rw [this] at hm; linarith
      have hdist : dist (x + ε, s) (z, s) < η0 := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        have : |x + ε - z| = |d| := by rw [hd, ← abs_neg]; ring_nf
        rw [this]; exact max_lt (by linarith) hη0
      have hW := (hUC' j _ hp'K _ hqK hdist).2.2
      rw [abs_lt] at hW
      have h16 : (d / ε) ^ 2 < (1 / 4) ^ 2 := by norm_num; linarith
      have h := abs_lt_of_sq_lt_sq h16 (by norm_num)
      rw [abs_div, abs_of_pos hεpos, div_lt_iff₀ hεpos] at h
      linarith
    have hd4' := hd4
    rw [abs_lt] at hd4'
    have hqint : (z, s) ∈ S.Qint := ⟨hqQ.1, by show S.g s < z; linarith⟩
    have hdistpq : dist (x, t) (z, s) < η0 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have : |x - z| ≤ ε + |d| := by
        have e : x - z = -(d + ε) := by rw [hd]; ring
        rw [e, abs_neg]; exact le_trans (abs_add_le _ _) (by rw [abs_of_pos hεpos]; linarith)
      exact max_lt (by linarith) (by rw [← hτ]; linarith)
    obtain ⟨hUd, hWd, -⟩ := hUC' j _ hpK _ hqK hdistpq
    rw [abs_lt] at hUd hWd
    -- Step 3: neither point is at the terminal date
    have htT : t < S.T := by
      rcases lt_or_eq_of_le hpQ.1.2 with h | h
      · exact h
      · exfalso; have := hTerm j (x, t) hpQ h; linarith
    have hsT : s < S.T := by
      rcases lt_or_eq_of_le hqQ.1.2 with h | h
      · exact h
      · exfalso; have := hTerm j (z, s) hqQ h; linarith
    -- Step 4: the two viscosity inequalities
    have hmaxU : IsMaxOn (fun p => U j p - S.pen1 ε δ β (z, s) p) S.Q (x, t) := by
      intro p hp
      have := hglob p hp (z, s) hqQ
      simp only [Setup.Psi] at this
      show U j p - S.pen1 ε δ β (z, s) p ≤ U j (x, t) - S.pen1 ε δ β (z, s) (x, t)
      linarith
    have hminW : IsMinOn (fun q => W j q - pen2 ε δ (x, t) q) S.Q (z, s) := by
      intro q hq
      have := hglob (x, t) hpQ q hq
      rw [S.Psi_eq, S.Psi_eq] at this
      show W j (z, s) - pen2 ε δ (x, t) (z, s) ≤ W j q - pen2 ε δ (x, t) q
      linarith
    have hsub := hU.2 j _ (x, t) (S.pen1_contDiff ε δ β (z, s)) hpQ htT hmaxU.isLocalMaxOn
    have hsup := hW.2 j _ (z, s) (pen2_contDiff ε δ (x, t)) hqint hsT hminW.isLocalMinOn
    simp only [Setup.lhs] at hsub hsup
    rw [S.dx_pen1 hεpos.ne', S.dt_pen1 hδpos.ne'] at hsub
    rw [dx_pen2 hεpos.ne', dt_pen2 hδpos.ne'] at hsup
    simp only at hsub hsup
    rw [← hd, ← hE] at hsub
    rw [← hd] at hsup
    obtain ⟨P, hP⟩ : ∃ P, P = -2 * d / ε ^ 2 := ⟨_, rfl⟩
    obtain ⟨e1, he1⟩ : ∃ e1, e1 = exp (-S.R t) := ⟨_, rfl⟩
    obtain ⟨e2, he2⟩ : ∃ e2, e2 = exp (-S.R s) := ⟨_, rfl⟩
    rw [← hP, ← he1] at hsub
    rw [← hP, ← he2] at hsup
    have hPabs : |P| ≤ 2 * A / ε := by
      rw [hP, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < ε ^ 2),
        div_le_div_iff₀ (by positivity) hεpos]
      have h2 : |(-2:ℝ)| = 2 := by norm_num
      rw [h2]
      have := mul_le_mul_of_nonneg_left hdA (by positivity : (0:ℝ) ≤ 2 * ε)
      linarith
    have he12 : |e1 - e2| ≤ L * (A * δ) := by
      have := S.exp_negR_lip hpQ.1 hqQ.1
      rw [← hL, ← he1, ← he2, ← hτ] at this
      exact le_trans this (mul_le_mul_of_nonneg_left hτA hL0)
    obtain ⟨err, herr⟩ : ∃ err, err = 2 * A / ε * (L * (A * δ)) := ⟨_, rfl⟩
    have herr0 : 0 ≤ err := by rw [herr]; positivity
    have hPe : |P * (e1 - e2)| ≤ err := by
      rw [abs_mul, herr]; exact mul_le_mul hPabs he12 (abs_nonneg _) (by positivity)
    have herr4 : err * (4 * (S.ybar + 1)) ≤ β * em := by
      have h1 : err * (4 * (S.ybar + 1)) * ε = 8 * (S.ybar + 1) * A * A * L * δ := by
        rw [herr]; field_simp; ring
      have h0 : 0 ≤ 8 * (S.ybar + 1) * A * A * δ := by positivity
      have h2 : 8 * (S.ybar + 1) * A * A * L * δ ≤ 8 * (S.ybar + 1) * A * A * (L + 1) * δ := by
        linarith
      have h3 : err * (4 * (S.ybar + 1)) * ε ≤ β * em * ε := by linarith
      exact le_of_mul_le_mul_right h3 hεpos
    have he1low : em ≤ e1 := by rw [he1]; exact S.exp_negR_ge hpQ.1
    have he1up : e1 ≤ exp (S.rhat * S.T) := by rw [he1]; exact S.exp_negR_le hpQ.1
    have he10 : 0 ≤ e1 := le_trans hem0.le he1low
    have hybe : S.ybar * err ≤ β / 4 := by
      have : β * em ≤ β := mul_le_of_le_one_right hβpos.le hem1
      have : 0 ≤ S.ybar * err := mul_nonneg hyb0 herr0
      linarith
    -- the marginal values are ordered, so the Hamiltonians are ordered
    have hμ : e2 * P ≤ e1 * (P + β * E) := by
      have h1 : -err ≤ P * (e1 - e2) := by rw [abs_le] at hPe; exact hPe.1
      have hβE : β ≤ β * E := le_mul_of_one_le_right hβpos.le hE1
      have h2 : em * β ≤ e1 * (β * E) :=
        le_trans (mul_le_mul_of_nonneg_right he1low hβpos.le) (mul_le_mul_of_nonneg_left hβE he10)
      have h3 : err * 4 ≤ em * β := by
        have : 0 ≤ err * S.ybar := mul_nonneg herr0 hyb0
        linarith
      linarith
    have hH := S.hHt hμ
    have hreal := EReal.coe_le_coe_iff.mp (le_trans hsub (le_trans hH hsup))
    -- Step 5: each term
    have hcoup : U (!j) (x, t) - W (!j) (z, s) ≤ U j (x, t) - W j (z, s) := by
      have := hmax' ((x, t), (z, s)) ⟨⟨hpQ, hxX⟩, ⟨hqQ, hzX⟩⟩
      simp only [Setup.Psi] at this; linarith
    have hlamc : S.lam j * ((U (!j) (x, t) - W (!j) (z, s)) - (U j (x, t) - W j (z, s))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (S.hlam j) (by linarith)
    have hy0 := S.hy0 j
    have hyb := S.hyb j
    have hyterm1 : S.y j * (e1 * β * E) ≤ S.ybar * (exp (S.rhat * S.T) * β * E) := by
      have hle : e1 * β * E ≤ exp (S.rhat * S.T) * β * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1up hβpos.le) (by positivity)
      exact mul_le_mul hyb hle (by positivity) hyb0
    have hyterm2 : S.y j * (P * (e1 - e2)) ≤ S.ybar * err :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hy0)
        (mul_le_mul hyb hPe (abs_nonneg _) hyb0)
    have hΓ : S.Γ = 1 + S.ybar * exp (S.rhat * S.T) := rfl
    have hpsiterm : β * S.Γ * E ≤ β * S.Γ * E * S.ψ x :=
      le_mul_of_one_le_right (by have := S.Γ_pos; positivity) hψ1
    have hΓE : β * S.Γ * E = β * E + S.ybar * (exp (S.rhat * S.T) * β * E) := by rw [hΓ]; ring
    have hβE : β ≤ β * E := le_mul_of_one_le_right hβpos.le hE1
    have hpos : 0 < S.ρ * (U j (x, t) - W j (z, s)) := mul_pos S.hρ (by linarith)
    have hρU : S.ρ * (U j (x, t) - W j (z, s)) = S.ρ * U j (x, t) - S.ρ * W j (z, s) := by ring
    have hyexp : S.y j * (e1 * (P + β * E)) - S.y j * (e2 * P) =
        S.y j * (e1 * β * E) + S.y j * (P * (e1 - e2)) := by ring
    have hlamexp : S.lam j * (U (!j) (x, t) - U j (x, t)) - S.lam j * (W (!j) (z, s) - W j (z, s)) =
        S.lam j * ((U (!j) (x, t) - W (!j) (z, s)) - (U j (x, t) - W j (z, s))) := by ring
    linarith
  -- choose the income state with the larger maximum
  obtain ⟨mt, hmtD, hmt⟩ := hDmc.exists_isMaxOn ⟨_, hstartD⟩ (hPsicont true)
  obtain ⟨mf, hmfD, hmf⟩ := hDmc.exists_isMaxOn ⟨_, hstartD⟩ (hPsicont false)
  have hj0 : Δ / 2 ≤ max (S.Psi U W ε δ β true mt) (S.Psi U W ε δ β false mf) := by
    cases j0
    · exact le_trans (le_trans hstart (hmf hstartD)) (le_max_right _ _)
    · exact le_trans (le_trans hstart (hmt hstartD)) (le_max_left _ _)
  rcases le_total (S.Psi U W ε δ β false mf) (S.Psi U W ε δ β true mt) with h | h
  · rw [max_eq_left h] at hj0
    exact final true mt hmtD (fun pq hpq => hmt hpq) (fun pq hpq => le_trans (hmf hpq) h) hj0
  · rw [max_eq_right h] at hj0
    exact final false mf hmfD (fun pq hpq => hmf hpq) (fun pq hpq => le_trans (hmt hpq) h) hj0

/-- **Corollary 24 (uniqueness).** Two constrained viscosity solutions of (17) that grow less
than linearly and agree at the terminal date agree on `𝒬`. -/
theorem Setup.uniqueness {V V' : Bool → ℝ × ℝ → ℝ}
    (hV : S.IsSub V ∧ S.IsSuper V) (hV' : S.IsSub V' ∧ S.IsSuper V')
    (gV : S.Growth V) (gV' : S.Growth V')
    (hTerm : ∀ j, ∀ p ∈ S.Q, p.2 = S.T → V j p = V' j p) :
    ∀ j, ∀ p ∈ S.Q, V j p = V' j p := by
  intro j p hp
  apply le_antisymm
  · exact S.comparison hV.1 hV'.2 gV gV' (fun j p hp h => (hTerm j p hp h).le) j p hp
  · exact S.comparison hV'.1 hV.2 gV' gV (fun j p hp h => (hTerm j p hp h).ge) j p hp

end MFG.Comparison
