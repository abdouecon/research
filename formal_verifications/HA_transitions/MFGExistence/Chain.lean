import MFGExistence.HouseholdSetup

/-!
# The income chain: jump counts, measurability, and jump probabilities
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ## Jump times and jump counts -/

@[simp] lemma jt_zero (ω : Path) : jt 0 ω = 0 := by simp [jt]

lemma jt_succ (n : ℕ) (ω : Path) : jt (n + 1) ω = jt n ω + ω n := by
  simp [jt, Finset.sum_range_succ]

@[simp] lemma jt_one (ω : Path) : jt 1 ω = ω 0 := by simp [jt]

lemma measurable_jt (n : ℕ) : Measurable (jt n) := by
  unfold jt
  exact Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)

lemma njumps_eq_iff {σ : ℝ} {ω : Path} {n : ℕ} :
    njumps σ ω = n ↔ (σ < jt (n + 1) ω ∧ ∀ m < n, jt (m + 1) ω ≤ σ) ∨
      ((∀ m, jt (m + 1) ω ≤ σ) ∧ n = 0) := by
  classical
  unfold njumps
  split_ifs with h
  · rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, fun m hm => le_of_not_gt (h2 m hm)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
      · exact ⟨h1, fun m hm => not_lt.mpr (h2 m hm)⟩
      · obtain ⟨m, hm⟩ := h
        exact absurd hm (not_lt.mpr (h1 m))
  · push Not at h
    constructor
    · rintro rfl; exact Or.inr ⟨h, rfl⟩
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact absurd h1 (not_lt.mpr (h n))
      · exact h2.symm

/-- If some jump happens after `σ`, the count is the least such index, and all earlier jumps
happen by `σ`. -/
lemma njumps_spec {σ : ℝ} {ω : Path} (h : ∃ n, σ < jt (n + 1) ω) :
    σ < jt (njumps σ ω + 1) ω ∧ ∀ m < njumps σ ω, jt (m + 1) ω ≤ σ := by
  rcases njumps_eq_iff.mp (rfl : njumps σ ω = njumps σ ω) with h1 | ⟨h1, _⟩
  · exact h1
  · obtain ⟨m, hm⟩ := h
    exact absurd hm (not_lt.mpr (h1 m))

lemma njumps_eq_zero_of_lt {σ : ℝ} {ω : Path} (h : σ < ω 0) : njumps σ ω = 0 :=
  njumps_eq_iff.mpr (Or.inl ⟨by simpa using h, fun m hm => absurd hm (Nat.not_lt_zero _)⟩)

/-- Before the first jump the chain is in its initial state. -/
lemma state_of_lt {j : Bool} {σ : ℝ} {ω : Path} (h : σ < ω 0) : state j σ ω = j := by
  simp [state, njumps_eq_zero_of_lt h]

/-- At least one jump by `σ` means the first jump happens by `σ`. -/
lemma first_le_of_njumps_ne_zero {σ : ℝ} {ω : Path} (h : njumps σ ω ≠ 0) : ω 0 ≤ σ := by
  rcases njumps_eq_iff.mp (rfl : njumps σ ω = njumps σ ω) with ⟨_, h2⟩ | ⟨h1, _⟩
  · simpa using h2 0 (Nat.pos_of_ne_zero h)
  · simpa using h1 0

/-- Two jumps by `σ` mean the first two jumps happen by `σ`. -/
lemma two_le_of_njumps {σ : ℝ} {ω : Path} (h : 2 ≤ njumps σ ω) : jt 2 ω ≤ σ := by
  rcases njumps_eq_iff.mp (rfl : njumps σ ω = njumps σ ω) with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2 1 (by omega)
  · exact h1 1

lemma measurableSet_njumps_eq (n : ℕ) :
    MeasurableSet {p : ℝ × Path | njumps p.1 p.2 = n} := by
  have hj : ∀ m, Measurable fun p : ℝ × Path => jt m p.2 :=
    fun m => (measurable_jt m).comp measurable_snd
  simp_rw [njumps_eq_iff]
  simp only [Set.ofPred_or, Set.ofPred_and]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) (MeasurableSet.inter ?_ ?_)
  · exact measurableSet_lt measurable_fst (hj _)
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
      measurableSet_le (hj _) measurable_fst
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => measurableSet_le (hj _) measurable_fst
  · exact MeasurableSet.const _

lemma measurable_njumps : Measurable (Function.uncurry njumps) := by
  refine measurable_to_countable' fun n => ?_
  have : (Function.uncurry njumps) ⁻¹' {n} = {p : ℝ × Path | njumps p.1 p.2 = n} := rfl
  rw [this]
  exact measurableSet_njumps_eq n

lemma measurable_state (j : Bool) : Measurable (Function.uncurry (state j)) := by
  unfold state
  exact (measurable_from_top (f := fun n : ℕ => xor j n.bodd)).comp measurable_njumps

lemma measurable_state_path (j : Bool) (σ : ℝ) : Measurable fun ω : Path => state j σ ω :=
  (measurable_state j).of_uncurry_left

lemma measurable_state_time (j : Bool) (ω : Path) : Measurable fun σ : ℝ => state j σ ω :=
  (measurable_state j).of_uncurry_right

/-! ## Exponential holding times -/

lemma expMeasure_Iic {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Iic x) = ENNReal.ofReal (1 - exp (-(r * x))) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr, ite_eq_left hx]

lemma expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Iic 0) = 0 := by
  rw [expMeasure_Iic hr le_rfl]; simp

lemma expMeasure_Ioi {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Ioi x) = ENNReal.ofReal (exp (-(r * x))) := by
  have := isProbabilityMeasure_expMeasure hr
  have h0 : 0 ≤ 1 - exp (-(r * x)) := by
    have : exp (-(r * x)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    linarith
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, expMeasure_Iic hr hx,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0]
  congr 1; ring

namespace Primitives

variable (M : Primitives)

lemma rate_pos (j : Bool) (k : ℕ) : 0 < M.rate j k := M.hlam _

lemma rate_zero (j : Bool) : M.rate j 0 = M.lam j := by simp [rate]

lemma rate_one (j : Bool) : M.rate j 1 = M.lam (!j) := by simp [rate]

lemma P_map_eval (j : Bool) (k : ℕ) :
    (M.P j).map (fun ω => ω k) = expMeasure (M.rate j k) :=
  Measure.infinitePi_map_eval _ k

lemma P_hold_mem (j : Bool) (k : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    M.P j {ω | ω k ∈ s} = expMeasure (M.rate j k) s := by
  rw [← M.P_map_eval j k, Measure.map_apply (measurable_pi_apply k) hs]; rfl

/-- Holding times are positive almost surely. -/
lemma ae_hold_pos (j : Bool) : ∀ᵐ ω ∂(M.P j), ∀ k, 0 < ω k := by
  rw [ae_all_iff]
  intro k
  have h := M.P_hold_mem j k (measurableSet_Iic (a := (0:ℝ)))
  rw [expMeasure_Iic_zero (M.rate_pos j k)] at h
  rw [ae_iff]
  have e : {a : Path | ¬0 < a k} = {ω | ω k ∈ Iic 0} := by ext ω; simp
  rw [e, h]

/-- `P(no jump on [0,h]) = e^{-λ_j h}`. -/
lemma P_no_jump (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    M.P j {ω | h < ω 0} = ENNReal.ofReal (exp (-(M.lam j * h))) := by
  rw [show {ω : Path | h < ω 0} = {ω | ω 0 ∈ Ioi h} from rfl, M.P_hold_mem j 0 measurableSet_Ioi,
    expMeasure_Ioi (M.rate_pos j 0) hh, M.rate_zero]

lemma P_first_le (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    M.P j {ω | ω 0 ≤ h} = ENNReal.ofReal (1 - exp (-(M.lam j * h))) := by
  rw [show {ω : Path | ω 0 ≤ h} = {ω | ω 0 ∈ Iic h} from rfl, M.P_hold_mem j 0 measurableSet_Iic,
    expMeasure_Iic (M.rate_pos j 0) hh, M.rate_zero]

/-- The first two holding times are independent. -/
lemma P_two_le (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    M.P j {ω | ω 0 ≤ h ∧ ω 1 ≤ h} =
      ENNReal.ofReal (1 - exp (-(M.lam j * h))) * ENNReal.ofReal (1 - exp (-(M.lam (!j) * h))) := by
  have hset : {ω : Path | ω 0 ≤ h ∧ ω 1 ≤ h} =
      Set.pi (({0, 1} : Finset ℕ) : Set ℕ) (fun _ => Iic h) := by
    ext ω; simp
  rw [hset, P, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Iic)]
  rw [Finset.prod_pair (by norm_num), expMeasure_Iic (M.rate_pos j 0) hh,
    expMeasure_Iic (M.rate_pos j 1) hh, M.rate_zero, M.rate_one]

end Primitives

end MFG.Household
