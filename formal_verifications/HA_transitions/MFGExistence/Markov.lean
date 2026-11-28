import MFGExistence.PathSurgery

/-!
# The Markov property of income at a fixed date

Step 3 of the proof of Lemma 25 rests on the Markov property of income: given the path up to a
date `h`, the path after `h` is the income process started at its state at `h`. On the canonical
space of holding times this reads (`markov`): under `P j`, a path has the law of `glue h ω ω'`,
where `ω` has law `P j` and, given `ω`, `ω'` has law `P (state j h ω)`.

The proof splits the law of the chain at its first jump, `P j = Exp(λ_j) ⊗ P (¬j)` up to prepending
the first holding time (`P_eq_map_pcons`), and argues by induction on the number of jumps by `h`,
using that the exponential law is memoryless (`lintegral_Ioi_expMeasure`). Almost every sequence
of holding times describes a path of the canonical space (`ae_nice`), by the second
Borel–Cantelli lemma.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal

/-! ## The exponential law is memoryless -/

lemma expMeasure_eq_withDensity (r : ℝ) :
    expMeasure r = volume.withDensity (exponentialPDF r) := rfl

lemma measurable_exponentialPDF (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

/-- Memorylessness: past `h`, the exponential law is the law of `h` plus an independent
exponential time, scaled by the probability `e^{-rh}` of reaching `h`. -/
lemma lintegral_Ioi_expMeasure {r h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in Ioi h, f x ∂(expMeasure r) =
      ENNReal.ofReal (exp (-(r * h))) * ∫⁻ x, f (h + x) ∂(expMeasure r) := by
  have hp := measurable_exponentialPDF r
  have hfh : Measurable fun x => f (h + x) := hf.comp (measurable_const_add h)
  rw [expMeasure_eq_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp hf measurableSet_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ hp hfh, ← lintegral_const_mul _ (hp.mul hfh),
    ← lintegral_indicator measurableSet_Ioi]
  conv_lhs => rw [← lintegral_add_left_eq_self _ h]
  refine lintegral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume] with x hx
  simp only [mem_singleton_iff] at hx
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [indicator_of_notMem (by simp only [mem_Ioi]; linarith)]
    simp [Pi.mul_apply, exponentialPDF_of_neg hneg]
  · rw [indicator_of_mem (by simp only [mem_Ioi]; linarith)]
    simp only [Pi.mul_apply]
    rw [exponentialPDF_of_nonneg (by linarith), exponentialPDF_of_nonneg hpos.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (exp_pos _).le]
    congr 2
    rw [show -(r * (h + x)) = -(r * h) + -(r * x) by ring, exp_add]
    ring

namespace Primitives

variable (M : Primitives)

/-! ## Almost every sequence of holding times describes a path of the canonical space -/

lemma ae_hold_ge_one (j : Bool) : ∀ᵐ ω ∂(M.P j), ∃ᶠ k in atTop, 1 ≤ ω k := by
  set s : ℕ → Set Path := fun k => {ω | 1 ≤ ω k} with hs
  have hsm : ∀ k, MeasurableSet (s k) := fun k =>
    measurableSet_le measurable_const (measurable_pi_apply k)
  have hind : iIndepSet s (M.P j) := by
    refine (iIndepSet_iff_meas_biInter hsm).mpr fun S => ?_
    have e : ⋂ i ∈ S, s i = Set.pi (↑S) (fun _ => Ici (1:ℝ)) := by
      ext ω; simp [hs]
    rw [e, P, Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ici)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← M.P_hold_mem j i measurableSet_Ici]
    rfl
  have hsum : ∑' k, M.P j (s k) = ∞ := by
    set L := max (M.lam false) (M.lam true) with hL
    have hlow : ∀ k, ENNReal.ofReal (exp (-(L * 1))) ≤ M.P j (s k) := by
      intro k
      have e : M.P j (s k) = expMeasure (M.rate j k) (Ici 1) := M.P_hold_mem j k measurableSet_Ici
      rw [e]
      have hr := M.rate_pos j k
      have hle : M.rate j k ≤ L := by
        unfold rate; rcases (xor j k.bodd) with _ | _
        · exact le_max_left _ _
        · exact le_max_right _ _
      calc ENNReal.ofReal (exp (-(L * 1))) ≤ ENNReal.ofReal (exp (-(M.rate j k * 1))) := by
            apply ENNReal.ofReal_le_ofReal; apply exp_le_exp.mpr; linarith
        _ = expMeasure (M.rate j k) (Ioi 1) := (expMeasure_Ioi hr zero_le_one).symm
        _ ≤ expMeasure (M.rate j k) (Ici 1) := measure_mono Ioi_subset_Ici_self
    refine top_unique (le_trans ?_ (tsum_le_tsum (fun k => hlow k)))
    rw [ENNReal.tsum_const_eq_top_of_ne_zero]
    exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  have h1 := measure_limsup_eq_one hsm hind hsum
  have hmeas : MeasurableSet (limsup s atTop) := MeasurableSet.measurableSet_limsup hsm
  have hae : ∀ᵐ ω ∂(M.P j), ω ∈ limsup s atTop := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hmeas).mpr h1
  filter_upwards [hae] with ω hω
  exact mem_limsup_iff_frequently_mem.mp hω

/-- Almost every sequence of holding times describes a path of the canonical space. -/
lemma ae_nice (j : Bool) : ∀ᵐ ω ∂(M.P j), Nice ω := by
  filter_upwards [M.ae_hold_pos j, M.ae_hold_ge_one j] with ω hpos hfreq
  refine ⟨hpos, fun x => ?_⟩
  have hmono := jt_mono (fun k => (hpos k).le)
  have key : ∀ m : ℕ, ∃ n, (m : ℝ) ≤ jt n ω := by
    intro m
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hkn, hk⟩ := (frequently_atTop.mp hfreq) n
      refine ⟨k + 1, ?_⟩
      have := hmono hkn
      simp only at this
      rw [jt_succ]; push_cast; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt x
  obtain ⟨n, hn⟩ := key m
  exact ⟨n, by linarith⟩

/-! ## The first jump -/

lemma rate_bnot (j : Bool) (k : ℕ) : M.rate (!j) k = M.rate j (k + 1) := by
  simp only [rate, Nat.bodd_succ]
  cases j <;> cases k.bodd <;> rfl

/-- The first holding time is exponential with rate `λ_j` and independent of the others, which are
the holding times of the chain started in the other state. -/
lemma P_eq_map_pcons (j : Bool) :
    M.P j = ((expMeasure (M.lam j)).prod (M.P (!j))).map (fun p => pcons p.1 p.2) := by
  have := isProbabilityMeasure_expMeasure (M.hlam j)
  have hPj : M.P j = Measure.infinitePi (fun k => expMeasure (M.rate j k)) := rfl
  have hPj' : M.P (!j) = Measure.infinitePi (fun k => expMeasure (M.rate (!j) k)) := rfl
  rw [hPj]
  symm
  refine Measure.eq_infinitePi (fun k => expMeasure (M.rate j k)) fun s t ht => ?_
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
  obtain ⟨t', ht'⟩ : ∃ t' : ℕ → Set ℝ, t' = fun k => if k ∈ s then t k else univ := ⟨_, rfl⟩
  have ht'1 : ∀ k ∈ s, t' k = t k := fun k hk => by simp [ht', hk]
  have ht'2 : ∀ k ∉ s, t' k = univ := fun k hk => by simp [ht', hk]
  have ht'm : ∀ k, MeasurableSet (t' k) := fun k => by
    by_cases hk : k ∈ s
    · rw [ht'1 k hk]; exact ht k
    · rw [ht'2 k hk]; exact MeasurableSet.univ
  have hsN : s ⊆ Finset.range (N + 1) := fun k hk => by
    have := Finset.mem_range.mp (hN hk); exact Finset.mem_range.mpr (by omega)
  have hpi : Set.pi (↑s) t = Set.pi ↑(Finset.range (N + 1)) t' := by
    ext ω
    simp only [Set.mem_pi, Finset.mem_coe]
    constructor
    · intro hω k _
      by_cases hk : k ∈ s
      · rw [ht'1 k hk]; exact hω k hk
      · rw [ht'2 k hk]; trivial
    · intro hω k hk
      have := hω k (hsN hk)
      rwa [ht'1 k hk] at this
  have hprod : ∏ i ∈ s, expMeasure (M.rate j i) (t i) =
      ∏ i ∈ Finset.range (N + 1), expMeasure (M.rate j i) (t' i) := by
    rw [← Finset.prod_subset hsN (fun k _ hk => by rw [ht'2 k hk, measure_univ])]
    exact Finset.prod_congr rfl fun k hk => by rw [ht'1 k hk]
  have hpre : (fun p : ℝ × Path => pcons p.1 p.2) ⁻¹' Set.pi ↑(Finset.range (N + 1)) t' =
      t' 0 ×ˢ Set.pi ↑(Finset.range N) (fun k => t' (k + 1)) := by
    ext ⟨x, ω⟩
    simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio, mem_prod]
    constructor
    · intro h
      exact ⟨h 0 (by omega), fun k hk => h (k + 1) (by omega)⟩
    · rintro ⟨h0, h1⟩ k hk
      rcases k with _ | k
      · exact h0
      · exact h1 k (by omega)
  have hmeasPi : MeasurableSet (Set.pi ↑(Finset.range (N + 1)) t') :=
    MeasurableSet.pi (Finset.countable_toSet _) fun k _ => ht'm k
  have hP1 : Measure.infinitePi (fun k => expMeasure (M.rate (!j) k))
      (Set.pi ↑(Finset.range N) (fun k => t' (k + 1))) =
      ∏ k ∈ Finset.range N, expMeasure (M.rate j (k + 1)) (t' (k + 1)) := by
    rw [Measure.infinitePi_pi _ (fun k _ => ht'm (k + 1))]
    exact Finset.prod_congr rfl fun k _ => by rw [M.rate_bnot]
  rw [hpi, hprod, Measure.map_apply measurable_pcons hmeasPi, hpre, Measure.prod_prod, hPj', hP1,
    Finset.prod_range_succ', M.rate_zero, mul_comm]

/-! ## The Markov property -/

lemma xor_bnot_bodd (j : Bool) (n : ℕ) : xor (!j) n.bodd = xor j (n + 1).bodd := by
  rw [Nat.bodd_succ]; cases j <;> cases n.bodd <;> rfl

/-- The Markov property on the event of exactly `n` jumps by `h`. -/
theorem markovN (n : ℕ) : ∀ (j : Bool) (h : ℝ) (G : Path → ℝ≥0∞), Measurable G →
    ∫⁻ ω, (Ev n h).indicator G ω ∂(M.P j) =
      ∫⁻ ω, (Ev n h).indicator
        (fun ω => ∫⁻ ω', G (glueN n h ω ω') ∂(M.P (xor j n.bodd))) ω ∂(M.P j) := by
  induction n with
  | zero =>
    intro j h G hG
    by_cases hh : 0 ≤ h
    swap
    · have : Ev 0 h = ∅ := by
        ext ω
        simp only [Ev, jt_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h0; exact absurd h0 hh
      simp [this]
    have := isProbabilityMeasure_expMeasure (M.hlam j)
    have hGc : Measurable fun q : ℝ × Path => G (pcons q.1 q.2) := hG.comp measurable_pcons
    have hF : Measurable fun x : ℝ => ∫⁻ ω, G (pcons x ω) ∂(M.P (!j)) :=
      hGc.lintegral_prod_right'
    have hEv : Ev 0 h = {ω | h < ω 0} := by
      ext ω; simp [Ev, hh]
    have hsec : ∀ x, ∫⁻ ω, (Ev 0 h).indicator G (pcons x ω) ∂(M.P (!j)) =
        (Ioi h).indicator (fun x => ∫⁻ ω, G (pcons x ω) ∂(M.P (!j))) x := by
      intro x
      by_cases hx : h < x
      · rw [indicator_of_mem (mem_Ioi.mpr hx)]
        exact lintegral_congr fun ω => indicator_of_mem ((pcons_mem_Ev_zero hh ω).mpr hx) _
      · rw [indicator_of_notMem (fun hm => hx (mem_Ioi.mp hm))]
        rw [← lintegral_zero]
        exact lintegral_congr fun ω =>
          indicator_of_notMem (fun hm => hx ((pcons_mem_Ev_zero hh ω).mp hm)) _
    have hL : ∫⁻ ω, (Ev 0 h).indicator G ω ∂(M.P j) =
        ENNReal.ofReal (exp (-(M.lam j * h))) *
          ∫⁻ x, ∫⁻ ω, G (pcons (h + x) ω) ∂(M.P (!j)) ∂(expMeasure (M.lam j)) := by
      have hI := hG.indicator (measurableSet_Ev 0 h)
      have hIc : Measurable fun q : ℝ × Path => (Ev 0 h).indicator G (pcons q.1 q.2) :=
        hI.comp measurable_pcons
      rw [M.P_eq_map_pcons j, lintegral_map hI measurable_pcons, lintegral_prod _ hIc.aemeasurable]
      simp only [hsec]
      rw [lintegral_indicator measurableSet_Ioi, lintegral_Ioi_expMeasure hh hF]
    have hK : ∫⁻ ω', G (pcons (h + ω' 0) (ptail ω')) ∂(M.P j) =
        ∫⁻ x, ∫⁻ ω, G (pcons (h + x) ω) ∂(M.P (!j)) ∂(expMeasure (M.lam j)) := by
      have hm : Measurable fun ω' : Path => G (pcons (h + ω' 0) (ptail ω')) :=
        hG.comp (measurable_pcons.comp
          ((measurable_const.add (measurable_pi_apply 0)).prodMk measurable_ptail))
      have hmc : Measurable fun q : ℝ × Path =>
          G (pcons (h + pcons q.1 q.2 0) (ptail (pcons q.1 q.2))) := hm.comp measurable_pcons
      rw [M.P_eq_map_pcons j, lintegral_map hm measurable_pcons, lintegral_prod _ hmc.aemeasurable]
      rfl
    rw [hL]
    simp only [Nat.bodd_zero, Bool.xor_false, glueN_zero]
    rw [lintegral_indicator_const (measurableSet_Ev 0 h), hK, hEv, M.P_no_jump j hh, mul_comm]
  | succ n ih =>
    intro j h G hG
    have := isProbabilityMeasure_expMeasure (M.hlam j)
    have hI := hG.indicator (measurableSet_Ev (n + 1) h)
    set H : Path → ℝ≥0∞ := (Ev (n + 1) h).indicator
      (fun ω => ∫⁻ ω', G (glueN (n + 1) h ω ω') ∂(M.P (xor j (n + 1).bodd))) with hH
    have hHm : Measurable H :=
      ((hG.comp (measurable_glueN (n + 1) h)).lintegral_prod_right').indicator
        (measurableSet_Ev (n + 1) h)
    have hsec : ∀ x, ∫⁻ ω, (Ev (n + 1) h).indicator G (pcons x ω) ∂(M.P (!j)) =
        ∫⁻ ω, H (pcons x ω) ∂(M.P (!j)) := by
      intro x
      have e1 : ∀ ω, (Ev (n + 1) h).indicator G (pcons x ω) =
          (Ev n (h - x)).indicator (fun ω => G (pcons x ω)) ω := by
        intro ω
        by_cases hm : ω ∈ Ev n (h - x)
        · rw [indicator_of_mem ((pcons_mem_Ev n h x ω).mpr hm), indicator_of_mem hm]
        · rw [indicator_of_notMem (fun h' => hm ((pcons_mem_Ev n h x ω).mp h')),
            indicator_of_notMem hm]
      have e2 : ∀ ω, H (pcons x ω) = (Ev n (h - x)).indicator
          (fun ω => ∫⁻ ω', G (pcons x (glueN n (h - x) ω ω')) ∂(M.P (xor (!j) n.bodd))) ω := by
        intro ω
        simp only [hH]
        by_cases hm : ω ∈ Ev n (h - x)
        · rw [indicator_of_mem ((pcons_mem_Ev n h x ω).mpr hm), indicator_of_mem hm,
            xor_bnot_bodd]
          simp only [glueN_pcons]
        · rw [indicator_of_notMem (fun h' => hm ((pcons_mem_Ev n h x ω).mp h')),
            indicator_of_notMem hm]
      simp only [e1, e2]
      exact ih (!j) (h - x) (fun ω => G (pcons x ω))
        (hG.comp (measurable_pcons.comp (measurable_const.prodMk measurable_id)))
    have hIc : Measurable fun q : ℝ × Path => (Ev (n + 1) h).indicator G (pcons q.1 q.2) :=
      hI.comp measurable_pcons
    have hHc : Measurable fun q : ℝ × Path => H (pcons q.1 q.2) := hHm.comp measurable_pcons
    rw [M.P_eq_map_pcons j, lintegral_map hI measurable_pcons, lintegral_map hHm measurable_pcons,
      lintegral_prod _ hIc.aemeasurable, lintegral_prod _ hHc.aemeasurable]
    exact lintegral_congr fun x => hsec x

/-- The law of the chain after `h`, given the path: the chain started in the state at `h`. -/
noncomputable def chainKer (j : Bool) (h : ℝ) : Kernel Path Path where
  toFun ω := M.P (state j h ω)
  measurable' := (measurable_of_countable M.P).comp (measurable_state_path j h)

lemma chainKer_apply (j : Bool) (h : ℝ) (ω : Path) : M.chainKer j h ω = M.P (state j h ω) := rfl

instance (j : Bool) (h : ℝ) : IsMarkovKernel (M.chainKer j h) :=
  ⟨fun ω => by rw [chainKer_apply]; infer_instance⟩

/-- A function of the path, integrated over `P j`, as the sum over the number of jumps by `h`. -/
lemma lintegral_eq_tsum_Ev (j : Bool) {h : ℝ} (hh : 0 ≤ h) (F : ℕ → Path → ℝ≥0∞)
    (hF : ∀ n, Measurable (F n)) :
    ∫⁻ ω, F (njumps h ω) ω ∂(M.P j) = ∑' n, ∫⁻ ω, (Ev n h).indicator (F n) ω ∂(M.P j) := by
  rw [← lintegral_tsum fun n => ((hF n).indicator (measurableSet_Ev n h)).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [M.ae_nice j] with ω hω
  rw [tsum_eq_single (njumps h ω)]
  · rw [indicator_of_mem ((mem_Ev_iff hω hh).mpr rfl)]
  · intro n hn
    exact indicator_of_notMem (fun hm => hn ((mem_Ev_iff hω hh).mp hm).symm) _

/-- **The Markov property of income at a fixed date.** Given the path up to `h`, the path after
`h` is the chain started in the state at `h`: `P j` is the law of `glue h ω ω'` when `ω` has law
`P j` and, given `ω`, `ω'` has law `P (state j h ω)`. -/
theorem markov (j : Bool) {h : ℝ} (hh : 0 ≤ h) :
    ((M.P j) ⊗ₘ M.chainKer j h).map (fun p => glue h p.1 p.2) = M.P j := by
  ext A hA
  have hGA : Measurable (A.indicator (1 : Path → ℝ≥0∞)) := measurable_one.indicator hA
  rw [Measure.map_apply (measurable_glue h) hA, Measure.compProd_apply ((measurable_glue h) hA)]
  have hR : M.P j A = ∫⁻ ω, (fun _ : ℕ => A.indicator (1 : Path → ℝ≥0∞)) (njumps h ω) ω ∂(M.P j) :=
    (lintegral_indicator_one hA).symm
  have hF : ∀ n, Measurable fun ω =>
      ∫⁻ ω', A.indicator (1 : Path → ℝ≥0∞) (glueN n h ω ω') ∂(M.P (xor j n.bodd)) :=
    fun n => (hGA.comp (measurable_glueN n h)).lintegral_prod_right'
  rw [hR, M.lintegral_eq_tsum_Ev j hh _ (fun _ => hGA)]
  simp only [fun n => M.markovN n j h _ hGA]
  rw [← M.lintegral_eq_tsum_Ev j hh _ hF]
  refine lintegral_congr fun ω => ?_
  show M.P (state j h ω) (glue h ω ⁻¹' A) =
    ∫⁻ ω', A.indicator 1 (glue h ω ω') ∂(M.P (state j h ω))
  rw [← lintegral_indicator_one ((measurable_glue_right h ω) hA)]
  rfl

/-! ## Consequences for integrals and null sets -/

lemma markov_lintegral (j : Bool) {h : ℝ} (hh : 0 ≤ h) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂(M.P j) = ∫⁻ ω, ∫⁻ ω', G (glue h ω ω') ∂(M.P (state j h ω)) ∂(M.P j) := by
  have hc : Measurable fun p : Path × Path => G (glue h p.1 p.2) := hG.comp (measurable_glue h)
  conv_lhs => rw [← M.markov j hh]
  rw [lintegral_map hG (measurable_glue h), Measure.lintegral_compProd hc]
  rfl

lemma markov_ae (j : Bool) {h : ℝ} (hh : 0 ≤ h) {p : Path → Prop} (hp : ∀ᵐ ω ∂(M.P j), p ω) :
    ∀ᵐ ω ∂(M.P j), ∀ᵐ ω' ∂(M.P (state j h ω)), p (glue h ω ω') := by
  rw [← M.markov j hh] at hp
  exact Measure.ae_ae_of_ae_compProd (ae_of_ae_map (measurable_glue h).aemeasurable hp)

lemma markov_integrable_comp (j : Bool) {h : ℝ} (hh : 0 ≤ h) {G : Path → ℝ}
    (hG : Integrable G (M.P j)) :
    Integrable (fun p : Path × Path => G (glue h p.1 p.2)) ((M.P j) ⊗ₘ M.chainKer j h) := by
  rw [← M.markov j hh] at hG
  exact (integrable_map_measure hG.aestronglyMeasurable (measurable_glue h).aemeasurable).mp hG

lemma markov_integrable (j : Bool) {h : ℝ} (hh : 0 ≤ h) {G : Path → ℝ}
    (hG : Integrable G (M.P j)) :
    (∀ᵐ ω ∂(M.P j), Integrable (fun ω' => G (glue h ω ω')) (M.P (state j h ω))) ∧
      Integrable (fun ω => ∫ ω', G (glue h ω ω') ∂(M.P (state j h ω))) (M.P j) := by
  have hc := M.markov_integrable_comp j hh hG
  refine ⟨?_, ?_⟩
  · exact ((Measure.integrable_compProd_iff hc.aestronglyMeasurable).mp hc).1
  · have := (show Integrable (fun p : Path × Path => G (glue h p.1 p.2))
      ((Kernel.const Unit (M.P j) ⊗ₖ Kernel.prodMkLeft Unit (M.chainKer j h)) ()) from hc)
    have h2 := this.integral_compProd
    simpa [chainKer_apply] using h2

lemma markov_integral (j : Bool) {h : ℝ} (hh : 0 ≤ h) {G : Path → ℝ}
    (hG : Integrable G (M.P j)) :
    ∫ ω, G ω ∂(M.P j) = ∫ ω, ∫ ω', G (glue h ω ω') ∂(M.P (state j h ω)) ∂(M.P j) := by
  have hc := M.markov_integrable_comp j hh hG
  have hG' := hG
  rw [← M.markov j hh] at hG'
  conv_lhs => rw [← M.markov j hh]
  rw [integral_map (measurable_glue h).aemeasurable hG'.aestronglyMeasurable,
    Measure.integral_compProd hc]
  rfl

end Primitives

end MFG.Household
