import MFGExistence.Deflator
import MFGExistence.Prop11iiiComp

/-!
# Proposition 11 (iii), second part: Dynkin's formula along one path

Along one income path, wealth (2),
`a(s) = e^{R(s)} (a₀ + ∫₀^s e^{-R} (y_{j} - c))`, is absolutely continuous with derivative
`y_{j(s)} + r(s) a(s) - c(s)` almost everywhere (`wpath_ac`), so a continuously differentiable
test function changes along wealth by the integral of its derivative times the drift
(`wpath_chain`, from the fundamental theorem of calculus for absolutely continuous functions).
At an income switch, the test function jumps from `φ_j` to `φ_{-j}` at the current wealth. Path by
path (`pathwise_dynkin`):
`φ_{j(t)}(a(t)) - φ_{j₀}(a₀) = ∫₀ᵗ φ'_{j(s)}(a(s)) (y + r a - c)(s) ds + Σ_{switches τ ≤ t}
(φ_{j(τ)}(a(τ)) - φ_{j(τ-)}(a(τ)))`.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped Interval

lemma jt_nonneg {ω : Path} (hω : Nice ω) (n : ℕ) : 0 ≤ jt n ω := by
  simpa using jt_mono hω.nonneg (Nat.zero_le n)

namespace Model

variable (M : Model)

/-- Wealth (2) along one path: initial wealth `a0`, income states `js`, consumption `cs`. -/
noncomputable def wpath (a0 : ℝ) (js : ℝ → Bool) (cs : ℝ → ℝ) (s : ℝ) : ℝ :=
  exp (M.R s) * (a0 + ∫ u in (0:ℝ)..s, exp (-M.R u) * (M.y (js u) - cs u))

/-- The drift of wealth, `y + r a - c`. -/
noncomputable def wdrift (a0 : ℝ) (js : ℝ → Bool) (cs : ℝ → ℝ) (s : ℝ) : ℝ :=
  M.r s * M.wpath a0 js cs s + M.y (js s) - cs s

lemma wpath_zero (a0 : ℝ) (js : ℝ → Bool) (cs : ℝ → ℝ) : M.wpath a0 js cs 0 = a0 := by
  simp [wpath, M.R_zero]

/-- Wealth along a path is absolutely continuous, with derivative `y + r a - c` almost
everywhere. -/
lemma wpath_ac (a0 : ℝ) {js : ℝ → Bool} (hjs : Measurable js) {cs : ℝ → ℝ} {β : ℝ}
    (hc : IntervalIntegrable cs volume 0 β) :
    AbsolutelyContinuousOnInterval (M.wpath a0 js cs) 0 β ∧
      ∀ᵐ s, s ∈ uIcc 0 β → HasDerivAt (M.wpath a0 js cs) (M.wdrift a0 js cs s) s := by
  have hII := M.intervalIntegrable_r
  have hB : 0 ≤ M.rhat := M.rhat_nonneg
  have hRac : AbsolutelyContinuousOnInterval M.R 0 β :=
    (hII 0 β).absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hrange : MapsTo M.R (uIcc 0 β) (Icc (-(M.rhat * |β|)) (M.rhat * |β|)) := by
    intro x hx
    have h1 := M.R_lip x 0
    rw [M.R_zero, sub_zero, sub_zero] at h1
    have hx' : |x| ≤ |β| := by
      rcases le_total 0 β with h | h
      · rw [uIcc_of_le h] at hx; rw [abs_of_nonneg hx.1, abs_of_nonneg h]; exact hx.2
      · rw [uIcc_of_ge h] at hx; rw [abs_of_nonpos hx.2, abs_of_nonpos h]; linarith [hx.1]
    have h2 : M.rhat * |x| ≤ M.rhat * |β| := mul_le_mul_of_nonneg_left hx' hB
    have h3 := abs_le.mp (le_trans h1 h2)
    exact ⟨h3.1, h3.2⟩
  have hEac : AbsolutelyContinuousOnInterval (exp ∘ M.R) 0 β :=
    (lipschitzOn_exp (M.rhat * |β|)).comp_absolutelyContinuousOnInterval hrange hRac
  have hy : IntervalIntegrable (fun u => M.y (js u)) volume 0 β :=
    intervalIntegrable_of_bdd ((measurable_from_top (f := M.y)).comp hjs) (B := M.y true)
      (fun s => by
        change |M.y (js s)| ≤ M.y true
        rw [abs_of_nonneg (M.y_nonneg _)]; exact M.y_le _) 0 β
  have hgI : IntervalIntegrable (fun u => exp (-M.R u) * (M.y (js u) - cs u)) volume 0 β :=
    (hy.sub hc).continuousOn_mul M.continuous_R.neg.rexp.continuousOn
  have hXac : AbsolutelyContinuousOnInterval
      (fun x => a0 + ∫ u in (0:ℝ)..x, exp (-M.R u) * (M.y (js u) - cs u)) 0 β := by
    have h1 := hgI.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h0 : AbsolutelyContinuousOnInterval (fun _ : ℝ => a0) 0 β :=
      (LipschitzWith.const a0).lipschitzOnWith.absolutelyContinuousOnInterval
    exact h0.fun_add h1
  refine ⟨hEac.fun_mul hXac, ?_⟩
  filter_upwards [(hII 0 β).ae_hasDerivAt_integral, hgI.ae_hasDerivAt_integral] with s hs1 hs2 hs
  have hR : HasDerivAt M.R (M.r s) s := hs1 hs 0 left_mem_uIcc
  have hX : HasDerivAt (fun x => a0 + ∫ u in (0:ℝ)..x, exp (-M.R u) * (M.y (js u) - cs u))
      (exp (-M.R s) * (M.y (js s) - cs s)) s := (hs2 hs 0 left_mem_uIcc).const_add a0
  have hW := hR.exp.mul hX
  change HasDerivAt (fun x => exp (M.R x) *
    (a0 + ∫ u in (0:ℝ)..x, exp (-M.R u) * (M.y (js u) - cs u))) _ s
  convert hW using 1
  unfold wdrift wpath
  have e : exp (M.R s) * exp (-M.R s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination -(M.y (js s) - cs s) * e

/-- **The chain rule along wealth.** For a continuously differentiable `φ` and `0 ≤ α ≤ β`,
`φ(a(β)) - φ(a(α)) = ∫_α^β φ'(a(s)) (y + r a - c)(s) ds`, and the integrand is integrable. -/
lemma wpath_chain {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (a0 : ℝ) {js : ℝ → Bool}
    (hjs : Measurable js) {cs : ℝ → ℝ} {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hc : IntervalIntegrable cs volume 0 β) :
    IntervalIntegrable (fun s => deriv φ (M.wpath a0 js cs s) * M.wdrift a0 js cs s)
        volume α β ∧
      φ (M.wpath a0 js cs β) - φ (M.wpath a0 js cs α) =
        ∫ s in α..β, deriv φ (M.wpath a0 js cs s) * M.wdrift a0 js cs s := by
  obtain ⟨hac, hder⟩ := M.wpath_ac a0 hjs hc
  obtain ⟨B, hB⟩ := hac.exists_bound
  obtain ⟨K, hK⟩ := (hφ.contDiffOn (s := Icc (-B) B)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (M.wpath a0 js cs) (uIcc 0 β) (Icc (-B) B) := fun x hx => by
    have := hB x hx
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp this
  have hφac : AbsolutelyContinuousOnInterval (φ ∘ M.wpath a0 js cs) 0 β :=
    hK.comp_absolutelyContinuousOnInterval hmaps hac
  have hsub : uIcc α β ⊆ uIcc 0 β := by
    rw [uIcc_of_le hαβ, uIcc_of_le (hα.trans hαβ)]
    exact Icc_subset_Icc hα le_rfl
  have hac' := hφac.mono hsub
  -- the derivative of `φ ∘ a`, almost everywhere on `[α, β]`
  have hderφ : ∀ᵐ s, s ∈ Ι α β →
      deriv (φ ∘ M.wpath a0 js cs) s = deriv φ (M.wpath a0 js cs s) * M.wdrift a0 js cs s := by
    filter_upwards [hder] with s hs hsI
    have hsI' : s ∈ uIcc 0 β := hsub (uIoc_subset_uIcc hsI)
    exact (((hφ.differentiable one_ne_zero) _).hasDerivAt.comp s (hs hsI')).deriv
  have hftc := hac'.integral_deriv_eq_sub
  simp only [Function.comp_apply] at hftc
  refine ⟨hac'.intervalIntegrable_deriv.congr_ae ?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_uIoc).mpr hderφ
  · rw [← hftc]
    exact intervalIntegral.integral_congr_ae hderφ

/-! ## Income switches along a path -/

/-- The change of the test function between switches: `φ'_{j(s)}(a(s)) (y + r a - c)(s)`. -/
noncomputable def dynD (φ : Bool → ℝ → ℝ) (a0 : ℝ) (j0 : Bool) (ω : Path) (cs : ℝ → ℝ)
    (s : ℝ) : ℝ :=
  deriv (φ (state j0 s ω)) (M.wpath a0 (fun u => state j0 u ω) cs s) *
    M.wdrift a0 (fun u => state j0 u ω) cs s

/-- The jump of the test function at the `(k+1)`-th switch, if it happens at `s`: from
`φ_{j_k}` to `φ_{-j_k}` at wealth `a(s)`, where `j_k = j₀ xor (k mod 2)` is the state after `k`
switches. -/
noncomputable def dynJ (φ : Bool → ℝ → ℝ) (a0 : ℝ) (j0 : Bool) (ω : Path) (cs : ℝ → ℝ) (k : ℕ)
    (s : ℝ) : ℝ :=
  φ (!xor j0 k.bodd) (M.wpath a0 (fun u => state j0 u ω) cs s) -
    φ (xor j0 k.bodd) (M.wpath a0 (fun u => state j0 u ω) cs s)

lemma state_eq_of_mem {j0 : Bool} {ω : Path} (hω : Nice ω) {n : ℕ} {s : ℝ}
    (h1 : jt n ω ≤ s) (h2 : s < jt (n + 1) ω) : state j0 s ω = xor j0 n.bodd := by
  simp only [state, njumps_eq_of hω.nonneg h1 h2]

lemma measurable_state_path_time (j0 : Bool) (ω : Path) :
    Measurable fun u => state j0 u ω := measurable_state_time j0 ω

/-- The induction behind `pathwise_dynkin`: on the `n`-th holding interval. -/
lemma pathwise_aux {φ : Bool → ℝ → ℝ} (hφ : ∀ b, ContDiff ℝ 1 (φ b)) (a0 : ℝ) (j0 : Bool)
    {ω : Path} (hω : Nice ω) {cs : ℝ → ℝ} {t : ℝ} (hc : IntervalIntegrable cs volume 0 t)
    (n : ℕ) : ∀ u, jt n ω ≤ u → u ≤ jt (n + 1) ω → u ≤ t →
      IntervalIntegrable (M.dynD φ a0 j0 ω cs) volume 0 u ∧
        φ (xor j0 n.bodd) (M.wpath a0 (fun u => state j0 u ω) cs u) - φ j0 a0 =
          (∫ s in (0:ℝ)..u, M.dynD φ a0 j0 ω cs s) +
            ∑ k ∈ Finset.range n, M.dynJ φ a0 j0 ω cs k (jt (k + 1) ω) := by
  have hjs := measurable_state_path_time j0 ω
  induction n with
  | zero =>
    intro u hu1 hu2 hut
    have hu : 0 ≤ u := by simpa using hu1
    have hcu : IntervalIntegrable cs volume 0 u := hc.mono_set (by
      rw [uIcc_of_le hu, uIcc_of_le (hu.trans hut)]; exact Icc_subset_Icc le_rfl hut)
    obtain ⟨hI, hch⟩ := M.wpath_chain (hφ j0) a0 hjs le_rfl hu hcu
    have heq : EqOn (fun s => deriv (φ j0) (M.wpath a0 (fun u => state j0 u ω) cs s) *
        M.wdrift a0 (fun u => state j0 u ω) cs s) (M.dynD φ a0 j0 ω cs) (Ioo 0 u) := by
      intro s hs
      have hst : state j0 s ω = j0 := by
        rw [state_eq_of_mem hω (n := 0) (by simpa using hs.1.le) (by
          simp only [zero_add, jt_one]; simp only [zero_add, jt_one] at hu2; linarith [hs.2])]
        simp
      simp only [dynD, hst]
    refine ⟨hI.congr_uIoo (by rw [uIoo_of_le hu]; exact heq), ?_⟩
    rw [M.wpath_zero] at hch
    simp only [Nat.bodd_zero, Bool.xor_false, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [hch]
    exact intervalIntegral.integral_congr_Ioo_of_le hu heq
  | succ n ih =>
    intro u hu1 hu2 hut
    set v := jt (n + 1) ω with hv
    have hv0 : 0 ≤ v := jt_nonneg hω (n + 1)
    have hvu : v ≤ u := hu1
    have hnv : jt n ω ≤ v := jt_mono hω.nonneg (Nat.le_succ n)
    obtain ⟨hIv, hidv⟩ := ih v hnv le_rfl (hvu.trans hut)
    have hcu : IntervalIntegrable cs volume 0 u := hc.mono_set (by
      rw [uIcc_of_le (hv0.trans hvu), uIcc_of_le ((hv0.trans hvu).trans hut)]
      exact Icc_subset_Icc le_rfl hut)
    obtain ⟨hI, hch⟩ := M.wpath_chain (hφ (xor j0 (n + 1).bodd)) a0 hjs hv0 hvu hcu
    have heq : EqOn (fun s => deriv (φ (xor j0 (n + 1).bodd))
        (M.wpath a0 (fun u => state j0 u ω) cs s) * M.wdrift a0 (fun u => state j0 u ω) cs s)
        (M.dynD φ a0 j0 ω cs) (Ioo v u) := by
      intro s hs
      have hst : state j0 s ω = xor j0 (n + 1).bodd :=
        state_eq_of_mem hω hs.1.le (lt_of_lt_of_le hs.2 hu2)
      simp only [dynD, hst]
    have hIvu : IntervalIntegrable (M.dynD φ a0 j0 ω cs) volume v u :=
      hI.congr_uIoo (by rw [uIoo_of_le hvu]; exact heq)
    refine ⟨hIv.trans hIvu, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hIv hIvu,
      ← intervalIntegral.integral_congr_Ioo_of_le hvu heq, ← hch, Finset.sum_range_succ]
    have hb : xor j0 (n + 1).bodd = !xor j0 n.bodd := by
      rw [Nat.bodd_succ]; cases j0 <;> cases n.bodd <;> rfl
    simp only [dynJ] at hidv ⊢
    rw [hb, ← hv]
    linarith [hidv]

/-- **Dynkin's formula along one path.** For test functions `φ_j` that are continuously
differentiable and a path of the canonical space,
`φ_{j(t)}(a(t)) - φ_{j₀}(a₀) = ∫₀ᵗ φ'_{j(s)}(a(s)) (y + r a - c)(s) ds + Σ_{k < N(t)} J_k`, where
`N(t)` is the number of switches by `t` and `J_k` the jump of the test function at the `(k+1)`-th
switch. -/
theorem pathwise_dynkin {φ : Bool → ℝ → ℝ} (hφ : ∀ b, ContDiff ℝ 1 (φ b)) (a0 : ℝ) (j0 : Bool)
    {ω : Path} (hω : Nice ω) {cs : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : IntervalIntegrable cs volume 0 t) :
    IntervalIntegrable (M.dynD φ a0 j0 ω cs) volume 0 t ∧
      φ (state j0 t ω) (M.wpath a0 (fun u => state j0 u ω) cs t) - φ j0 a0 =
        (∫ s in (0:ℝ)..t, M.dynD φ a0 j0 ω cs s) +
          ∑ k ∈ Finset.range (njumps t ω), M.dynJ φ a0 j0 ω cs k (jt (k + 1) ω) := by
  obtain ⟨h1, h2⟩ := hω.njumps_spec ht
  exact M.pathwise_aux hφ a0 j0 hω hc (njumps t ω) t h1 h2.le le_rfl

end Model

end MFG.Household
