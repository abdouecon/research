import MFGExistence.Population

/-!
# Averages of plans

The proof of Lemma 19 takes Cesàro means of a maximizing sequence of plans. The mean of plans
is a plan (`isPPlan_cesaro`), wealth is affine in the plan so the mean of feasible plans is
feasible (`wealth_avg`, `pfeasI_cesaro`), and by Jensen's inequality for the concave utility its
payoff is at least the mean of the payoffs (`JI_cesaro`).
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## Jensen's inequality for utility -/

lemma util_avg {γ : ℝ} (hγ : 0 < γ) {s : Finset ℕ} (hs : s.Nonempty) {c : ℕ → ℝ}
    (hc : ∀ n ∈ s, 0 ≤ c n) (hpos : 1 ≤ γ → ∀ n ∈ s, 0 < c n) :
    (∑ n ∈ s, util γ (c n)) / s.card ≤ util γ ((∑ n ∈ s, c n) / s.card) := by
  have hcard : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hw0 : ∀ n ∈ s, (0:ℝ) ≤ 1 / s.card := fun _ _ => by positivity
  have hw1 : ∑ n ∈ s, (1:ℝ) / s.card = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]; field_simp
  have key : ∀ {D : Set ℝ}, ConcaveOn ℝ D (util γ) → (∀ n ∈ s, c n ∈ D) →
      (∑ n ∈ s, util γ (c n)) / s.card ≤ util γ ((∑ n ∈ s, c n) / s.card) := by
    intro D hD hmem
    have := hD.le_map_sum hw0 hw1 hmem
    simp only [smul_eq_mul] at this
    rw [← Finset.mul_sum, ← Finset.mul_sum] at this
    have e1 : ∀ x : ℝ, 1 / (s.card : ℝ) * x = x / s.card := fun x => by ring
    rw [e1, e1] at this
    exact this
  by_cases hγ1 : 1 ≤ γ
  · exact key (util_strictConcaveOn hγ).concaveOn fun n hn => hpos hγ1 n hn
  · push Not at hγ1
    exact key (util_strictConcaveOn_Ici hγ hγ1).concaveOn hc

lemma abs_util_avg_le {γ : ℝ} (hγ : 0 < γ) {s : Finset ℕ} (hs : s.Nonempty) {c : ℕ → ℝ}
    (hc : ∀ n ∈ s, 0 ≤ c n) (hpos : 1 ≤ γ → ∀ n ∈ s, 0 < c n) :
    |util γ ((∑ n ∈ s, c n) / s.card)| ≤ ∑ n ∈ s, |util γ (c n)| := by
  have hcard : (1:ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hS0 : 0 ≤ ∑ n ∈ s, |util γ (c n)| := Finset.sum_nonneg fun n _ => abs_nonneg _
  rw [abs_le]
  constructor
  · have h1 := util_avg hγ hs hc hpos
    have h2 : -(∑ n ∈ s, |util γ (c n)|) ≤ ∑ n ∈ s, util γ (c n) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun n _ => neg_abs_le _
    have h3 : -(∑ n ∈ s, |util γ (c n)|) ≤ (∑ n ∈ s, util γ (c n)) / s.card := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image c hs
    have havg : (∑ n ∈ s, c n) / s.card ≤ c m := by
      rw [div_le_iff₀ (by linarith)]
      calc ∑ n ∈ s, c n ≤ ∑ _n ∈ s, c m := Finset.sum_le_sum fun n hn => hmax n hn
        _ = c m * s.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hle : util γ ((∑ n ∈ s, c n) / s.card) ≤ |util γ (c m)| := by
      have hav0 : 0 ≤ (∑ n ∈ s, c n) / s.card :=
        div_nonneg (Finset.sum_nonneg hc) (by linarith)
      rcases lt_or_eq_of_le hav0 with hpos' | hz
      · exact le_trans (util_mono hγ hpos' havg) (le_abs_self _)
      · by_cases hγ1 : 1 ≤ γ
        · exfalso
          have : 0 < ∑ n ∈ s, c n := Finset.sum_pos (fun n hn => hpos hγ1 n hn) hs
          rw [← hz] at hav0
          have := div_pos this (by linarith : (0:ℝ) < s.card)
          linarith
        · push Not at hγ1
          rw [← hz, util_zero_of_lt_one hγ1]; exact abs_nonneg _
    exact le_trans hle (Finset.single_le_sum (f := fun n => |util γ (c n)|)
      (fun n _ => abs_nonneg _) hm)

/-- Wealth of the average of plans is the average of their wealth. -/
lemma wealth_avg (y : Bool → ℝ) (D : ℝ → ℝ) (a : ℝ) (j : Bool) {s : Finset ℕ}
    (hs : s.Nonempty) (c : ℕ → ℝ → Path → ℝ) (σ : ℝ) (ω : Path)
    (hI : ∀ n ∈ s, IntervalIntegrable (fun τ => exp (-D τ) * (y (state j τ ω) - c n τ ω))
      volume 0 σ) :
    wealth y D a j (fun τ ω => (∑ n ∈ s, c n τ ω) / s.card) σ ω =
      (∑ n ∈ s, wealth y D a j (c n) σ ω) / s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  unfold wealth
  have e : (fun τ => exp (-D τ) * (y (state j τ ω) - (∑ n ∈ s, c n τ ω) / s.card)) =
      fun τ => (∑ n ∈ s, exp (-D τ) * (y (state j τ ω) - c n τ ω)) / s.card := by
    funext τ
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_finsetSum hI]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

namespace Model

variable (M : Model)

/-- The average of the first `N + 1` plans of a sequence. -/
noncomputable def cesaro (cs : ℕ → ℝ → IState × Path → ℝ) (N : ℕ) : ℝ → IState × Path → ℝ :=
  fun σ p => (∑ n ∈ Finset.range (N + 1), cs n σ p) / (N + 1)

lemma isPPlan_cesaro {cs : ℕ → ℝ → IState × Path → ℝ} (hc : ∀ n, IsPPlan (cs n)) (N : ℕ) :
    IsPPlan (cesaro cs N) := by
  refine ⟨?_, fun σ p => ?_, fun σ hσ x ω ω' hn hn' hs => ?_⟩
  · exact (Finset.measurable_sum _ fun n _ => (hc n).meas).div_const _
  · exact div_nonneg (Finset.sum_nonneg fun n _ => (hc n).nonneg σ p) (by positivity)
  · unfold cesaro
    rw [Finset.sum_congr rfl fun n _ => (hc n).adapted σ hσ x ω ω' hn hn' hs]

lemma card_range_succ (N : ℕ) : ((Finset.range (N + 1)).card : ℝ) = N + 1 := by
  rw [Finset.card_range]; push_cast; ring

lemma pw_cesaro {cs : ℕ → ℝ → IState × Path → ℝ} (N : ℕ) (σ : ℝ) (p : IState × Path)
    (hI : ∀ n, IntervalIntegrable (fun s => cs n s p) volume 0 σ) :
    M.pw (cesaro cs N) σ p = (∑ n ∈ Finset.range (N + 1), M.pw (cs n) σ p) / (N + 1) := by
  unfold pw
  have hs : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have h := wealth_avg M.y (M.Dt 0) p.1.1 p.1.2 hs (fun n => sec (cs n) p.1) σ p.2
    (fun n _ => by
      have e : (fun τ => exp (-M.Dt 0 τ) * (M.y (state p.1.2 τ p.2) - sec (cs n) p.1 τ p.2)) =
          fun τ => exp (-M.Dt 0 τ) * M.y (state p.1.2 τ p.2) - exp (-M.Dt 0 τ) * cs n τ p := by
        funext τ; unfold sec; ring
      rw [e]
      exact (M.intervalIntegrable_ey_t 0 p.1.2 p.2 0 σ).sub
        ((hI n).continuousOn_mul (M.continuous_Dt 0).neg.rexp.continuousOn))
  rw [card_range_succ] at h
  have e : sec (cesaro cs N) p.1 =
      fun τ ω => (∑ n ∈ Finset.range (N + 1), sec (cs n) p.1 τ ω) / (N + 1) := by
    funext τ ω; rfl
  rw [e]; exact h

lemma pfeasI_cesaro {ν : Measure IState} {cs : ℕ → ℝ → IState × Path → ℝ}
    (hf : ∀ n, M.PFeasI ν (cs n)) (N : ℕ) : M.PFeasI ν (cesaro cs N) := by
  have hall : ∀ᵐ p ∂(M.popP ν), ∀ n, ∀ σ, 0 ≤ σ →
      IntervalIntegrable (fun s => cs n s p) volume 0 σ ∧ M.abar ≤ M.pw (cs n) σ p :=
    ae_all_iff.mpr hf
  filter_upwards [hall] with p hp
  intro σ hσ
  refine ⟨?_, ?_⟩
  · have : IntervalIntegrable (∑ n ∈ Finset.range (N + 1), fun s => cs n s p) volume 0 σ :=
      IntervalIntegrable.sum _ fun n _ => (hp n σ hσ).1
    rw [Finset.sum_fn] at this
    exact this.div_const _
  · rw [M.pw_cesaro N σ p fun n => (hp n σ hσ).1, le_div_iff₀ (by positivity)]
    calc M.abar * (N + 1) = ∑ _n ∈ Finset.range (N + 1), M.abar := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ n ∈ Finset.range (N + 1), M.pw (cs n) σ p :=
          Finset.sum_le_sum fun n _ => (hp n σ hσ).2

/-- **Concavity of the payoff.** The payoff of the average of plans is at least the average of
their payoffs. -/
theorem JI_cesaro {ν : Measure IState} {cs : ℕ → ℝ → IState × Path → ℝ}
    (hc : ∀ n, IsPPlan (cs n)) (hb : ∀ n, M.JI ν (cs n) ≠ ⊥) (N : ℕ) :
    M.JI ν (cesaro cs N) ≠ ⊥ ∧
      (∑ n ∈ Finset.range (N + 1), (M.JI ν (cs n)).toReal) / (N + 1) ≤
        (M.JI ν (cesaro cs N)).toReal := by
  have hs : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have hd : ∀ n, M.PPos (M.pmeasI ν) (cs n) ∧ Integrable (M.prun (cs n)) (M.pmeasI ν) :=
    fun n => M.JI_ne_bot (hb n)
  have hposall : ∀ᵐ q ∂(M.pmeasI ν), 1 ≤ M.γ → ∀ n, 0 < cs n q.1 q.2 := by
    by_cases hγ : 1 ≤ M.γ
    · have : ∀ᵐ q ∂(M.pmeasI ν), ∀ n, 0 < cs n q.1 q.2 := ae_all_iff.mpr fun n => (hd n).1 hγ
      filter_upwards [this] with q hq using fun _ => hq
    · exact ae_of_all _ fun q h => absurd h hγ
  have hcp := isPPlan_cesaro hc N
  have hsum : Integrable (fun q => ∑ n ∈ Finset.range (N + 1), |M.prun (cs n) q|) (M.pmeasI ν) :=
    integrable_finsetSum _ fun n _ => (hd n).2.abs
  have hpt : ∀ᵐ q ∂(M.pmeasI ν), |M.prun (cesaro cs N) q| ≤
      ∑ n ∈ Finset.range (N + 1), |M.prun (cs n) q| ∧
      (∑ n ∈ Finset.range (N + 1), M.prun (cs n) q) / (N + 1) ≤ M.prun (cesaro cs N) q := by
    filter_upwards [hposall] with q hq
    have hpos' : 1 ≤ M.γ → ∀ n ∈ Finset.range (N + 1), 0 < cs n q.1 q.2 :=
      fun h n _ => hq h n
    have hnn : ∀ n ∈ Finset.range (N + 1), 0 ≤ cs n q.1 q.2 := fun n _ => (hc n).nonneg _ _
    have h1 := abs_util_avg_le M.hγ hs hnn hpos'
    have h2 := util_avg M.hγ hs hnn hpos'
    rw [card_range_succ] at h1 h2
    have he := exp_pos (-(M.ρ * q.1))
    unfold prun cesaro
    constructor
    · rw [abs_mul, abs_of_pos he]
      calc exp (-(M.ρ * q.1)) * |util M.γ ((∑ n ∈ Finset.range (N + 1), cs n q.1 q.2) / (N + 1))|
          ≤ exp (-(M.ρ * q.1)) * ∑ n ∈ Finset.range (N + 1), |util M.γ (cs n q.1 q.2)| :=
            mul_le_mul_of_nonneg_left h1 he.le
        _ = ∑ n ∈ Finset.range (N + 1), |exp (-(M.ρ * q.1)) * util M.γ (cs n q.1 q.2)| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by rw [abs_mul, abs_of_pos he]
    · rw [← Finset.mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 he.le
  have hint : Integrable (M.prun (cesaro cs N)) (M.pmeasI ν) :=
    hsum.mono' (M.measurable_prun hcp.meas).aestronglyMeasurable
      (hpt.mono fun q hq => by rw [Real.norm_eq_abs]; exact hq.1)
  have hpos : M.PPos (M.pmeasI ν) (cesaro cs N) := by
    intro hγ
    filter_upwards [hposall] with q hq
    exact div_pos (Finset.sum_pos (fun n _ => hq hγ n) hs) (by positivity)
  rw [M.JI_eq hpos hint]
  refine ⟨EReal.coe_ne_bot _, ?_⟩
  rw [EReal.toReal_coe]
  have e : ∀ n, (M.JI ν (cs n)).toReal = ∫ q, M.prun (cs n) q ∂(M.pmeasI ν) := fun n => by
    rw [M.JI_eq (hd n).1 (hd n).2, EReal.toReal_coe]
  simp only [e]
  rw [← integral_finsetSum _ fun n _ => (hd n).2, ← integral_div]
  exact integral_mono_ae ((integrable_finsetSum _ fun n _ => (hd n).2).div_const _) hint
    (hpt.mono fun q hq => hq.2)

end Model

end MFG.Household
