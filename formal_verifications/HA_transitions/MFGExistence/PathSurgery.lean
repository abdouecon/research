import MFGExistence.Chain

/-!
# Path surgery: the income path after a date, and a history glued to a fresh path

For a date `h ≥ 0` and a path `ω` with `n = njumps h ω` jumps by `h`:

* `shift h ω` is the path after `h`: its first holding time runs from `h` to the next jump,
  `jt (n+1) ω - h`, and the others are those of `ω` after that jump.
* `glue h ω ω'` follows the history of `ω` up to `h` and continues with `ω'`: its first `n`
  holding times are those of `ω`, the next one ends at `h + ω' 0`, and the others are those of
  `ω'`.

On the canonical space of income paths (`Nice`), `glue h ω (shift h ω) = ω`,
`shift h (glue h ω ω') = ω'`, the history of `glue h ω ω'` up to `h` is that of `ω`, and after
`h` its income state is that of the chain started at `state j h ω` along `ω'`. These are the
operations behind the split of a path into its parts before and after `t + h` in Step 3 of the
proof of Lemma 25.
-/

namespace MFG.Household

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-! ## Jump dates on the canonical space -/

lemma jt_mono {ω : Path} (hω : ∀ k, 0 ≤ ω k) : Monotone fun n => jt n ω := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [jt_succ]; linarith [hω n]

lemma Nice.nonneg {ω : Path} (hω : Nice ω) : ∀ k, 0 ≤ ω k := fun k => (hω.1 k).le

/-- With nonnegative holding times, `n` jumps by `σ` means that the `n`-th jump happens by `σ`
and the next one after `σ`. -/
lemma njumps_eq_of {ω : Path} (hω : ∀ k, 0 ≤ ω k) {σ : ℝ} {n : ℕ} (h1 : jt n ω ≤ σ)
    (h2 : σ < jt (n + 1) ω) : njumps σ ω = n :=
  njumps_eq_iff.mpr (Or.inl ⟨h2, fun m hm => le_trans (jt_mono hω (by omega : m + 1 ≤ n)) h1⟩)

lemma njumps_bracket {ω : Path} {σ : ℝ} (hσ : 0 ≤ σ) (hex : ∃ N, σ < jt (N + 1) ω) :
    jt (njumps σ ω) ω ≤ σ ∧ σ < jt (njumps σ ω + 1) ω := by
  obtain ⟨h1, h2⟩ := njumps_spec hex
  refine ⟨?_, h1⟩
  rcases Nat.eq_zero_or_pos (njumps σ ω) with h0 | hpos
  · rw [h0, jt_zero]; exact hσ
  · obtain ⟨m, hm⟩ : ∃ m, njumps σ ω = m + 1 := ⟨njumps σ ω - 1, by omega⟩
    rw [hm]; exact h2 m (by omega)

lemma Nice.exists_gt {ω : Path} (hω : Nice ω) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ n, σ < jt (n + 1) ω := by
  obtain ⟨N, hN⟩ := hω.2 σ
  rcases N with _ | n
  · rw [jt_zero] at hN; linarith
  · exact ⟨n, hN⟩

lemma Nice.njumps_spec {ω : Path} (hω : Nice ω) {σ : ℝ} (hσ : 0 ≤ σ) :
    jt (njumps σ ω) ω ≤ σ ∧ σ < jt (njumps σ ω + 1) ω :=
  njumps_bracket hσ (hω.exists_gt hσ)

/-! ## Prepending a holding time -/

/-- The path with first holding time `x`, followed by the holding times of `ω`. -/
def pcons (x : ℝ) (ω : Path) : Path
  | 0 => x
  | k + 1 => ω k

/-- The holding times of `ω` after the first. -/
def ptail (ω : Path) : Path := fun k => ω (k + 1)

@[simp] lemma pcons_zero (x : ℝ) (ω : Path) : pcons x ω 0 = x := rfl

@[simp] lemma pcons_succ (x : ℝ) (ω : Path) (k : ℕ) : pcons x ω (k + 1) = ω k := rfl

@[simp] lemma ptail_pcons (x : ℝ) (ω : Path) : ptail (pcons x ω) = ω := rfl

lemma pcons_ptail (ω : Path) : pcons (ω 0) (ptail ω) = ω := by
  funext k; cases k <;> rfl

lemma jt_pcons (x : ℝ) (ω : Path) (n : ℕ) : jt (n + 1) (pcons x ω) = x + jt n ω := by
  induction n with
  | zero => simp [jt]
  | succ n ih => rw [jt_succ, ih, jt_succ, pcons_succ]; ring

lemma measurable_pcons : Measurable fun p : ℝ × Path => pcons p.1 p.2 := by
  refine measurable_pi_iff.mpr fun k => ?_
  rcases k with _ | k
  · exact measurable_fst
  · exact (measurable_pi_apply k).comp measurable_snd

lemma measurable_ptail : Measurable ptail :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply (k + 1)

/-! ## Gluing with a given number of jumps -/

/-- The path that follows the first `n` holding times of `ω`, then a holding time that ends at
`h + ω' 0`, then the holding times of `ω'`. -/
noncomputable def glueN (n : ℕ) (h : ℝ) (ω ω' : Path) : Path := fun k =>
  if k < n then ω k else if k = n then h - jt n ω + ω' 0 else ω' (k - n)

lemma jt_glueN_of_le {n m : ℕ} (hm : m ≤ n) (h : ℝ) (ω ω' : Path) :
    jt m (glueN n h ω ω') = jt m ω := by
  unfold jt
  refine Finset.sum_congr rfl fun k hk => ?_
  have : k < n := lt_of_lt_of_le (Finset.mem_range.mp hk) hm
  simp [glueN, this]

lemma glueN_self (n : ℕ) (h : ℝ) (ω ω' : Path) : glueN n h ω ω' n = h - jt n ω + ω' 0 := by
  simp [glueN]

lemma glueN_add (n : ℕ) (h : ℝ) (ω ω' : Path) (m : ℕ) :
    glueN n h ω ω' (n + 1 + m) = ω' (m + 1) := by
  have h1 : ¬ (n + 1 + m < n) := by omega
  have h2 : n + 1 + m ≠ n := by omega
  simp only [glueN, h1, h2, ite_false]
  congr 1; omega

lemma jt_glueN_add (n : ℕ) (h : ℝ) (ω ω' : Path) (m : ℕ) :
    jt (n + 1 + m) (glueN n h ω ω') = h + jt (m + 1) ω' := by
  induction m with
  | zero =>
    rw [Nat.add_zero, jt_succ, jt_glueN_of_le le_rfl, glueN_self, zero_add, jt_one]
    ring
  | succ m ih =>
    rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, jt_succ, ih, glueN_add,
      jt_succ (m + 1)]
    ring

lemma glueN_pcons (n : ℕ) (h x : ℝ) (ω ω' : Path) :
    glueN (n + 1) h (pcons x ω) ω' = pcons x (glueN n (h - x) ω ω') := by
  funext k
  rcases k with _ | k
  · simp [glueN]
  · simp only [glueN, pcons_succ, jt_pcons]
    by_cases hk : k < n
    · simp [hk]
    · by_cases hk' : k = n
      · subst hk'; simp; ring
      · have e1 : ¬ (k + 1 < n + 1) := by omega
        have e2 : k + 1 ≠ n + 1 := by omega
        simp only [e1, e2, hk, hk', ite_false]
        congr 1; omega

lemma glueN_zero (h : ℝ) (ω ω' : Path) : glueN 0 h ω ω' = pcons (h + ω' 0) (ptail ω') := by
  funext k
  rcases k with _ | k
  · simp [glueN]
  · simp [glueN, ptail]

lemma measurable_glueN (n : ℕ) (h : ℝ) : Measurable fun p : Path × Path => glueN n h p.1 p.2 := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold glueN
  by_cases hk : k < n
  · simp only [hk, ite_true]; exact (measurable_pi_apply k).comp measurable_fst
  · by_cases hk' : k = n
    · subst hk'
      simp only [lt_irrefl, ite_true, ite_false]
      have h1 : Measurable fun p : Path × Path => jt k p.1 := (measurable_jt k).comp measurable_fst
      have h2 : Measurable fun p : Path × Path => p.2 0 :=
        (measurable_pi_apply 0).comp measurable_snd
      exact (measurable_const.sub h1).add h2
    · simp only [hk, hk', ite_false]
      exact (measurable_pi_apply _).comp measurable_snd

/-- The event that exactly `n` jumps happen by `h`: the `n`-th by `h` and the next after `h`. -/
def Ev (n : ℕ) (h : ℝ) : Set Path := {ω | jt n ω ≤ h ∧ h < jt (n + 1) ω}

lemma measurableSet_Ev (n : ℕ) (h : ℝ) : MeasurableSet (Ev n h) :=
  (measurableSet_le (measurable_jt n) measurable_const).inter
    (measurableSet_lt measurable_const (measurable_jt (n + 1)))

lemma pcons_mem_Ev (n : ℕ) (h x : ℝ) (ω : Path) :
    pcons x ω ∈ Ev (n + 1) h ↔ ω ∈ Ev n (h - x) := by
  simp only [Ev, mem_ofPred_eq, jt_pcons]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

lemma pcons_mem_Ev_zero {h x : ℝ} (hh : 0 ≤ h) (ω : Path) : pcons x ω ∈ Ev 0 h ↔ h < x := by
  simp [Ev, hh]

lemma mem_Ev_iff {ω : Path} (hω : Nice ω) {h : ℝ} (hh : 0 ≤ h) {n : ℕ} :
    ω ∈ Ev n h ↔ njumps h ω = n := by
  constructor
  · rintro ⟨h1, h2⟩; exact njumps_eq_of hω.nonneg h1 h2
  · rintro rfl; exact hω.njumps_spec hh

/-! ## Gluing at a date and the path after a date -/

/-- The path that follows the history of `ω` up to `h` and continues with `ω'` after `h`. -/
noncomputable def glue (h : ℝ) (ω ω' : Path) : Path := glueN (njumps h ω) h ω ω'

/-- The path after the date `h`. -/
noncomputable def shift (h : ℝ) (ω : Path) : Path := fun k =>
  if k = 0 then jt (njumps h ω + 1) ω - h else ω (njumps h ω + k)

lemma measurable_njumps_path (h : ℝ) : Measurable (njumps h) :=
  measurable_njumps.of_uncurry_left

lemma measurable_glue (h : ℝ) : Measurable fun p : Path × Path => glue h p.1 p.2 := by
  have hF : Measurable fun q : ℕ × (Path × Path) => glueN q.1 h q.2.1 q.2.2 :=
    measurable_from_prod_countable_right fun n => measurable_glueN n h
  exact hF.comp (((measurable_njumps_path h).comp measurable_fst).prodMk measurable_id)

lemma measurable_glue_right (h : ℝ) (ω : Path) : Measurable (glue h ω) :=
  (measurable_glue h).comp (measurable_const.prodMk measurable_id)

lemma measurable_shift (h : ℝ) : Measurable (shift h) := by
  refine measurable_pi_iff.mpr fun k => ?_
  unfold shift
  by_cases hk : k = 0
  · simp only [hk, ite_true]
    have hF : Measurable fun q : ℕ × Path => jt (q.1 + 1) q.2 - h :=
      measurable_from_prod_countable_right fun n => (measurable_jt (n + 1)).sub_const h
    exact hF.comp ((measurable_njumps_path h).prodMk measurable_id)
  · simp only [hk, ite_false]
    have hF : Measurable fun q : ℕ × Path => q.2 (q.1 + k) :=
      measurable_from_prod_countable_right fun n => measurable_pi_apply (n + k)
    exact hF.comp ((measurable_njumps_path h).prodMk measurable_id)

section Surgery

variable {h : ℝ} {ω ω' : Path}

lemma glue_pos (hω : Nice ω) (hh : 0 ≤ h) (hω' : ∀ k, 0 < ω' k) :
    ∀ k, 0 < glue h ω ω' k := by
  intro k
  obtain ⟨h1, -⟩ := hω.njumps_spec hh
  unfold glue glueN
  split_ifs with hk1 hk2
  · exact hω.1 k
  · linarith [hω' 0]
  · exact hω' _

lemma jt_glue_add (h : ℝ) (ω ω' : Path) (m : ℕ) :
    jt (njumps h ω + 1 + m) (glue h ω ω') = h + jt (m + 1) ω' :=
  jt_glueN_add _ _ _ _ m

lemma jt_glue_of_le {m : ℕ} (hm : m ≤ njumps h ω) : jt m (glue h ω ω') = jt m ω :=
  jt_glueN_of_le hm _ _ _

lemma nice_glue (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') : Nice (glue h ω ω') := by
  refine ⟨glue_pos hω hh hω'.1, fun x => ?_⟩
  obtain ⟨m, hm⟩ := hω'.exists_gt (le_max_right (x - h) 0)
  refine ⟨njumps h ω + 1 + m, ?_⟩
  rw [jt_glue_add]
  linarith [le_max_left (x - h) 0]

/-- Before `h`, the glued path jumps when `ω` does. -/
lemma njumps_glue_of_lt (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ < h) : njumps τ (glue h ω ω') = njumps τ ω := by
  obtain ⟨n, hn⟩ : ∃ n, n = njumps h ω := ⟨_, rfl⟩
  obtain ⟨hn1, hn2⟩ := hω.njumps_spec hh
  rw [← hn] at hn1 hn2
  obtain ⟨hm1, hm2⟩ := hω.njumps_spec hτ0
  obtain ⟨m, hm⟩ : ∃ m, m = njumps τ ω := ⟨_, rfl⟩
  rw [← hm] at hm1 hm2 ⊢
  have hmn : m ≤ n := by
    by_contra hc
    push Not at hc
    have := jt_mono hω.nonneg (show n + 1 ≤ m by omega)
    simp only at this
    linarith
  have hpos := glue_pos hω hh hω'.1 (h := h)
  apply njumps_eq_of (fun k => (hpos k).le)
  · rw [jt_glue_of_le (by rw [← hn]; exact hmn)]; exact hm1
  · rcases lt_or_eq_of_le hmn with hlt | heq
    · rw [jt_glue_of_le (by rw [← hn]; omega)]; exact hm2
    · have := jt_glue_add h ω ω' 0
      rw [Nat.add_zero, ← hn, zero_add, jt_one] at this
      rw [heq, this]
      linarith [hω'.1 0]

/-- After `h`, the glued path has the jumps of `ω` up to `h` and then those of `ω'`. -/
lemma njumps_glue_add (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') {τ : ℝ} (hτ : 0 ≤ τ) :
    njumps (h + τ) (glue h ω ω') = njumps h ω + njumps τ ω' := by
  obtain ⟨hn1, -⟩ := hω.njumps_spec hh
  obtain ⟨hm1, hm2⟩ := hω'.njumps_spec hτ
  have hpos := glue_pos hω hh hω'.1 (h := h)
  apply njumps_eq_of (fun k => (hpos k).le)
  · rcases Nat.eq_zero_or_pos (njumps τ ω') with h0 | hp
    · rw [h0, Nat.add_zero, jt_glue_of_le le_rfl]; linarith
    · obtain ⟨m, hm⟩ : ∃ m, njumps τ ω' = m + 1 := ⟨njumps τ ω' - 1, by omega⟩
      rw [hm] at hm1 ⊢
      rw [show njumps h ω + (m + 1) = njumps h ω + 1 + m by omega, jt_glue_add]
      linarith
  · rw [show njumps h ω + njumps τ ω' + 1 = njumps h ω + 1 + njumps τ ω' by omega, jt_glue_add]
    linarith

lemma njumps_glue (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') :
    njumps h (glue h ω ω') = njumps h ω := by
  have := njumps_glue_add hω hh hω' le_rfl
  rw [add_zero, njumps_eq_zero_of_lt (hω'.1 0), Nat.add_zero] at this
  exact this

lemma state_glue_add (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') (j : Bool) {τ : ℝ}
    (hτ : 0 ≤ τ) : state j (h + τ) (glue h ω ω') = state (state j h ω) τ ω' := by
  unfold state
  rw [njumps_glue_add hω hh hω' hτ, Nat.bodd_add, Bool.xor_assoc]

/-- The glued path has the history of `ω` up to `h`. -/
lemma sameHist_glue (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') : SameHist h (glue h ω ω') ω := by
  intro τ hτ
  rcases lt_or_eq_of_le hτ.2 with hlt | heq
  · rw [njumps_glue_of_lt hω hh hω' hτ.1 hlt]
  · rw [heq, njumps_glue hω hh hω']

lemma state_glue_of_le (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') (j : Bool) {τ : ℝ}
    (hτ : τ ∈ Icc 0 h) : state j τ (glue h ω ω') = state j τ ω := by
  unfold state; rw [sameHist_glue hω hh hω' τ hτ]

/-- Gluing preserves equal histories after `h`. -/
lemma sameHist_glue_glue (hω : Nice ω) (hh : 0 ≤ h) {ω₁ ω₂ : Path} (h₁ : Nice ω₁)
    (h₂ : Nice ω₂) {σ : ℝ} (hs : SameHist σ ω₁ ω₂) :
    SameHist (h + σ) (glue h ω ω₁) (glue h ω ω₂) := by
  intro τ hτ
  rcases lt_or_ge τ h with hlt | hge
  · rw [njumps_glue_of_lt hω hh h₁ hτ.1 hlt, njumps_glue_of_lt hω hh h₂ hτ.1 hlt]
  · have e : τ = h + (τ - h) := by ring
    have hτ' : τ - h ∈ Icc 0 σ := ⟨by linarith, by linarith [hτ.2]⟩
    rw [e, njumps_glue_add hω hh h₁ hτ'.1, njumps_glue_add hω hh h₂ hτ'.1, Nat.bodd_add,
      Nat.bodd_add, hs _ hτ']

lemma jt_shift {n : ℕ} (hn : njumps h ω = n) (m : ℕ) :
    jt (m + 1) (shift h ω) = jt (n + 1 + m) ω - h := by
  induction m with
  | zero => simp [jt, shift, hn]
  | succ m ih =>
    rw [jt_succ, ih, show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, jt_succ]
    have : shift h ω (m + 1) = ω (n + 1 + m) := by
      simp only [shift, Nat.add_one_ne_zero, ite_false, hn]
      congr 1; omega
    rw [this]; ring

lemma nice_shift (hω : Nice ω) (hh : 0 ≤ h) : Nice (shift h ω) := by
  obtain ⟨-, hn2⟩ := hω.njumps_spec hh
  refine ⟨fun k => ?_, fun x => ?_⟩
  · unfold shift
    split_ifs with hk
    · linarith
    · exact hω.1 _
  · obtain ⟨N, hN⟩ := hω.2 (x + h)
    refine ⟨N + 1, ?_⟩
    rw [jt_shift rfl]
    have := jt_mono hω.nonneg (show N ≤ njumps h ω + 1 + N by omega)
    simp only at this
    linarith

lemma njumps_shift (hω : Nice ω) (hh : 0 ≤ h) {τ : ℝ} (hτ : 0 ≤ τ) :
    njumps (h + τ) ω = njumps h ω + njumps τ (shift h ω) := by
  obtain ⟨hn1, -⟩ := hω.njumps_spec hh
  obtain ⟨hm1, hm2⟩ := (nice_shift hω hh).njumps_spec hτ
  apply njumps_eq_of hω.nonneg
  · rcases Nat.eq_zero_or_pos (njumps τ (shift h ω)) with h0 | hp
    · rw [h0, Nat.add_zero]; linarith
    · obtain ⟨m, hm⟩ : ∃ m, njumps τ (shift h ω) = m + 1 := ⟨njumps τ (shift h ω) - 1, by omega⟩
      rw [hm] at hm1 ⊢
      rw [jt_shift rfl] at hm1
      rw [show njumps h ω + (m + 1) = njumps h ω + 1 + m by omega]
      linarith
  · rw [jt_shift rfl] at hm2
    rw [show njumps h ω + njumps τ (shift h ω) + 1 = njumps h ω + 1 + njumps τ (shift h ω) by
      omega]
    linarith

lemma state_shift (hω : Nice ω) (hh : 0 ≤ h) (j : Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    state j (h + τ) ω = state (state j h ω) τ (shift h ω) := by
  unfold state
  rw [njumps_shift hω hh hτ, Nat.bodd_add, Bool.xor_assoc]

/-- Equal histories up to `h + σ` give equal histories of the paths after `h` up to `σ`. -/
lemma sameHist_shift {ω₁ ω₂ : Path} (h₁ : Nice ω₁) (h₂ : Nice ω₂) (hh : 0 ≤ h) {σ : ℝ}
    (hσ : 0 ≤ σ) (hs : SameHist (h + σ) ω₁ ω₂) : SameHist σ (shift h ω₁) (shift h ω₂) := by
  intro τ hτ
  have e1 := hs h ⟨hh, by linarith⟩
  have e2 := hs (h + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [njumps_shift h₁ hh hτ.1, njumps_shift h₂ hh hτ.1, Nat.bodd_add, Nat.bodd_add, e1] at e2
  simpa using e2

lemma glue_shift : glue h ω (shift h ω) = ω := by
  funext k
  unfold glue glueN
  split_ifs with hk1 hk2
  · rfl
  · subst hk2
    simp only [shift, ite_true]
    rw [jt_succ]; ring
  · simp only [shift]
    have hk : k - njumps h ω ≠ 0 := by omega
    simp only [hk, ite_false]
    congr 1; omega

lemma shift_glue (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') : shift h (glue h ω ω') = ω' := by
  funext k
  unfold shift
  rw [njumps_glue hω hh hω']
  split_ifs with hk
  · subst hk
    have := jt_glue_add h ω ω' 0
    rw [Nat.add_zero, zero_add, jt_one] at this
    rw [this]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    unfold glue
    rw [show njumps h ω + (m + 1) = njumps h ω + 1 + m by omega, glueN_add]

/-- Gluing at `h` depends on the first path only through its history up to `h`. -/
lemma glue_glue (hω : Nice ω) (hh : 0 ≤ h) (hω' : Nice ω') (ω'' : Path) :
    glue h (glue h ω ω') ω'' = glue h ω ω'' := by
  have e := njumps_glue hω hh hω'
  show glueN (njumps h (glue h ω ω')) h (glue h ω ω') ω'' = glueN (njumps h ω) h ω ω''
  rw [e]
  funext k
  simp only [glueN]
  split_ifs with hk1 hk2
  · unfold glue; simp [glueN, hk1]
  · subst hk2; unfold glue; rw [jt_glueN_of_le le_rfl]
  · rfl

end Surgery

end MFG.Household
