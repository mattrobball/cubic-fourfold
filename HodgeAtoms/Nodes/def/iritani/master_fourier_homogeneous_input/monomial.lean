module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Antidiagonal
public import TauCeti.Data.Finsupp.MapDomain

public section

namespace HodgeAtoms

variable {J I : Type*} [DecidableEq J] [DecidableEq I] (e : J ≃ I) (d : I → ℕ)

/-- A bulk monomial on `J` is odd-squarefree for the degrees transported by `e`
when every odd coordinate occurs at most once. -/
def monomialOddSquarefree (m : J →₀ ℕ) : Prop :=
  ∀ j, Odd (d (e j)) → m j ≤ 1

/-- A monomial is odd-squarefree exactly when every odd coordinate occurs at
most once. -/
theorem monomialOddSquarefree_iff (m : J →₀ ℕ) :
    monomialOddSquarefree e d m ↔ ∀ j, Odd (d (e j)) → m j ≤ 1 := by
  exact Iff.rfl

/-- The bulk monomial index on `I`: an even finitely supported part and a finite
set of odd coordinates, as used by the graded Novikov bulk completion. -/
abbrev BulkMonomialIndex (d : I → ℕ) : Type _ :=
  ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)}

/-- Push a monomial on `J` forward along `e` and split it into its even part and
its set of odd coordinates. -/
noncomputable def monomialEquivForward (m : J →₀ ℕ) : BulkMonomialIndex d :=
  let mI := Finsupp.equivMapDomain e m
  (mI.subtypeDomain (fun a => Even (d a)),
    (mI.support.filter (fun a => Odd (d a))).subtype (fun a => Odd (d a)))

/-- The forward pushforward of a monomial, in split form. -/
theorem monomialEquivForward_eq (m : J →₀ ℕ) : monomialEquivForward e d m =
    ((Finsupp.equivMapDomain e m).subtypeDomain (fun a => Even (d a)),
      ((Finsupp.equivMapDomain e m).support.filter (fun a => Odd (d a))).subtype
        (fun a => Odd (d a))) := by
  rfl

/-- The exponents on `I` of the monomial assembled from a bulk index. -/
noncomputable def monomialIndexExponent (mb : BulkMonomialIndex d) : I →₀ ℕ :=
  mb.1.mapDomain Subtype.val + ∑ a ∈ mb.2, Finsupp.single a.val 1

/-- The assembled index exponents of a bulk monomial are its even part mapped
into `I` plus the indicator sum of its odd coordinates. -/
theorem monomialIndexExponent_eq (mb : BulkMonomialIndex d) :
    monomialIndexExponent d mb =
      mb.1.mapDomain Subtype.val + ∑ a ∈ mb.2, Finsupp.single a.val 1 := by
  rfl

/-- Assemble a monomial on `J` from an even part and a finite set of odd
coordinates on `I`, pulled back along `e.symm`. -/
noncomputable def monomialEquivInverse (mb : BulkMonomialIndex d) : J →₀ ℕ :=
  Finsupp.equivMapDomain e.symm (monomialIndexExponent d mb)

theorem equivMapDomain_apply_eq (m : J →₀ ℕ) (j : J) :
    (Finsupp.equivMapDomain e m) (e j) = m j := by
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective e.injective m j

theorem equivMapDomain_symm_apply_eq (x : I →₀ ℕ) (a : I) :
    (Finsupp.equivMapDomain e.symm x) (e.symm a) = x a := by
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.mapDomain_apply_of_injective e.symm.injective x a

/-- The odd-coordinate sum of a bulk index vanishes at even coordinates and is
at most one at odd coordinates. -/
theorem oddSum_apply_le_one (s : Finset {a : I // Odd (d a)}) (a : I) :
    (∑ b ∈ s, Finsupp.single b.val 1) a ≤ 1 := by
  rw [Finsupp.finsetSum_apply]
  have h : (∑ b ∈ s, Finsupp.single b.val (1 : ℕ) a) =
      (s.filter (fun b => b.val = a)).card := by
    have h1 : (∑ b ∈ s, Finsupp.single b.val (1 : ℕ) a) =
        ∑ b ∈ s, (if b.val = a then 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b.val = a <;> simp [hb]
    rw [h1, ← Finset.sum_filter]
    simp
  rw [h]
  refine Finset.card_le_one.mpr fun b hb c hc => ?_
  rw [Finset.mem_filter] at hb hc
  exact Subtype.ext (hb.2.trans hc.2.symm)

theorem oddSum_apply_of_odd (s : Finset {a : I // Odd (d a)}) {a : I} (ha : Odd (d a)) :
    (∑ b ∈ s, Finsupp.single b.val 1) a = if (⟨a, ha⟩ : {x : I // Odd (d x)}) ∈ s then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  by_cases hmem : (⟨a, ha⟩ : {x : I // Odd (d x)}) ∈ s
  · rw [if_pos hmem]
    rw [Finset.sum_eq_single (⟨a, ha⟩ : {x : I // Odd (d x)})]
    · simp
    · intro b _ hb
      by_cases hba : b.val = a
      · exact absurd (Subtype.ext hba) hb
      · simp [Finsupp.single_apply, hba]
    · intro hcon
      exact absurd hmem hcon
  · rw [if_neg hmem]
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hba : b.val = a
    · subst hba
      exact absurd hb hmem
    · simp [Finsupp.single_apply, hba]

theorem oddSum_apply_of_even (s : Finset {a : I // Odd (d a)}) {a : I} (ha : Even (d a)) :
    (∑ b ∈ s, Finsupp.single b.val 1) a = 0 := by
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro b _
  have hne : b.val ≠ a := by
    intro h
    rw [← h] at ha
    exact Nat.not_even_iff_odd.mpr b.property ha
  simp [Finsupp.single_apply, hne]

theorem evenMapDomain_apply_of_odd (mb : BulkMonomialIndex d) {a : I} (ha : Odd (d a)) :
    (mb.1.mapDomain Subtype.val) a = 0 := by
  refine Finsupp.mapDomain_of_notMem_range mb.1 a fun h => ?_
  obtain ⟨⟨x, hx⟩, hxx⟩ := h
  exact Nat.not_even_iff_odd.mpr ha (hxx ▸ hx)

theorem monomialIndexExponent_apply_even (mb : BulkMonomialIndex d) {a : I}
    (ha : Even (d a)) :
    monomialIndexExponent d mb a = mb.1 ⟨a, ha⟩ := by
  unfold monomialIndexExponent
  rw [Finsupp.add_apply, oddSum_apply_of_even d mb.2 ha, add_zero]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective mb.1 ⟨a, ha⟩

theorem monomialIndexExponent_apply_odd (mb : BulkMonomialIndex d) {a : I}
    (ha : Odd (d a)) :
    monomialIndexExponent d mb a =
      if (⟨a, ha⟩ : {x : I // Odd (d x)}) ∈ mb.2 then 1 else 0 := by
  unfold monomialIndexExponent
  rw [Finsupp.add_apply, evenMapDomain_apply_of_odd d mb ha, zero_add]
  exact oddSum_apply_of_odd d mb.2 ha

theorem monomialIndexExponent_apply_le_one_of_odd (mb : BulkMonomialIndex d) {a : I}
    (ha : Odd (d a)) :
    monomialIndexExponent d mb a ≤ 1 := by
  rw [monomialIndexExponent_apply_odd d mb ha]
  by_cases h : (⟨a, ha⟩ : {x : I // Odd (d x)}) ∈ mb.2 <;> simp [h]

theorem equivMapDomain_equivMapDomain_symm (x : I →₀ ℕ) :
    Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm x) = x := by
  ext a
  have h := equivMapDomain_apply_eq e (Finsupp.equivMapDomain e.symm x) (e.symm a)
  rw [Equiv.apply_symm_apply] at h
  rw [h, equivMapDomain_symm_apply_eq e x a]

theorem equivMapDomain_symm_equivMapDomain (m : J →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e m) = m := by
  ext j
  have h := equivMapDomain_symm_apply_eq e (Finsupp.equivMapDomain e m) (e j)
  rw [Equiv.symm_apply_apply] at h
  rw [h, equivMapDomain_apply_eq e m j]

theorem monomialEquivInverse_squarefree (mb : BulkMonomialIndex d) :
    monomialOddSquarefree e d (monomialEquivInverse e d mb) := by
  intro j hj
  have h : (monomialEquivInverse e d mb) j =
      monomialIndexExponent d mb (e j) := by
    unfold monomialEquivInverse
    have hh := equivMapDomain_symm_apply_eq e (monomialIndexExponent d mb) (e j)
    rwa [Equiv.symm_apply_apply] at hh
  rw [h]
  exact monomialIndexExponent_apply_le_one_of_odd d mb hj

/-- Odd-squarefree monomials on `J` correspond, along `e`, to pairs of an even
finitely supported monomial and a finite set of odd coordinates on `I`. -/
@[blueprint "master_fourier_homogeneous_input_monomial_equiv"]
noncomputable def monomialEquiv :
    {m : J →₀ ℕ // monomialOddSquarefree e d m} ≃ BulkMonomialIndex d where
  toFun h := monomialEquivForward e d h.val
  invFun mb := ⟨monomialEquivInverse e d mb, monomialEquivInverse_squarefree e d mb⟩
  left_inv := by
    intro ⟨m, hm⟩
    apply Subtype.ext
    ext j
    show (Finsupp.equivMapDomain e.symm
      (monomialIndexExponent d (monomialEquivForward e d m))) j = m j
    have hj : (Finsupp.equivMapDomain e.symm
        (monomialIndexExponent d (monomialEquivForward e d m))) j =
        monomialIndexExponent d (monomialEquivForward e d m) (e j) := by
      have hh := equivMapDomain_symm_apply_eq e
        (monomialIndexExponent d (monomialEquivForward e d m)) (e j)
      rwa [Equiv.symm_apply_apply] at hh
    rw [hj]
    rcases Nat.even_or_odd (d (e j)) with hev | hodd
    · rw [monomialIndexExponent_apply_even d _ hev]
      show ((Finsupp.equivMapDomain e m).subtypeDomain (fun a => Even (d a))) ⟨e j, hev⟩ = m j
      rw [Finsupp.subtypeDomain_apply]
      exact equivMapDomain_apply_eq e m j
    · rw [monomialIndexExponent_apply_odd d _ hodd]
      have hmem : (⟨e j, hodd⟩ : {x : I // Odd (d x)}) ∈
          (monomialEquivForward e d m).2 ↔ m j ≠ 0 := by
        simp only [monomialEquivForward, Finset.mem_subtype, Finset.mem_filter,
          Finsupp.mem_support_iff]
        rw [equivMapDomain_apply_eq e m j]
        exact ⟨fun h => h.1, fun h => ⟨h, hodd⟩⟩
      have hle : m j ≤ 1 := hm j hodd
      by_cases hz : m j = 0
      · rw [if_neg (fun h => (hmem.mp h) hz)]
        exact hz.symm
      · rw [if_pos (hmem.mpr hz)]
        omega
  right_inv := by
    intro mb
    apply Prod.ext
    · ext ⟨a, ha⟩
      show ((Finsupp.equivMapDomain e (monomialEquivInverse e d mb)).subtypeDomain
        (fun a => Even (d a))) ⟨a, ha⟩ = mb.1 ⟨a, ha⟩
      rw [Finsupp.subtypeDomain_apply]
      unfold monomialEquivInverse
      rw [equivMapDomain_equivMapDomain_symm e]
      exact monomialIndexExponent_apply_even d mb ha
    · ext ⟨a, ha⟩
      simp only [monomialEquivForward, Finset.mem_subtype, Finset.mem_filter,
        Finsupp.mem_support_iff]
      unfold monomialEquivInverse
      rw [equivMapDomain_equivMapDomain_symm e, monomialIndexExponent_apply_odd d mb ha]
      by_cases h : (⟨a, ha⟩ : {x : I // Odd (d x)}) ∈ mb.2 <;> simp [h, ha]

theorem equivMapDomain_apply (m : J →₀ ℕ) (a : I) :
    (Finsupp.equivMapDomain e m) a = m (e.symm a) := by
  have h := equivMapDomain_apply_eq e m (e.symm a)
  rwa [Equiv.apply_symm_apply] at h

theorem monomialOddSquarefree_equivMapDomain {m : J →₀ ℕ} :
    monomialOddSquarefree e d m ↔
      ∀ a, Odd (d a) → (Finsupp.equivMapDomain e m) a ≤ 1 := by
  constructor
  · intro h a ha
    rw [equivMapDomain_apply e]
    exact h (e.symm a) (by simpa using ha)
  · intro h j hj
    have hh := h (e j) hj
    rwa [equivMapDomain_apply_eq e m j] at hh

/-- The forward direction of `monomialEquiv` is the split of the pushed-forward
monomial into even and odd parts. -/
theorem monomialEquiv_apply (h : {m : J →₀ ℕ // monomialOddSquarefree e d m}) :
    monomialEquiv e d h = monomialEquivForward e d h.val := by
  unfold monomialEquiv
  rfl

/-- The inverse direction of `monomialEquiv` assembles the monomial from the
index exponent, pulled back along `e.symm`. -/
theorem monomialEquiv_symm_val (mb : BulkMonomialIndex d) :
    ((monomialEquiv e d).symm mb).val =
      Finsupp.equivMapDomain e.symm (monomialIndexExponent d mb) := by
  unfold monomialEquiv monomialEquivInverse
  rfl

theorem monomialIndexExponent_monomialEquiv
    (h : {m : J →₀ ℕ // monomialOddSquarefree e d m}) :
    monomialIndexExponent d (monomialEquiv e d h) =
      Finsupp.equivMapDomain e h.val := by
  ext a
  rcases Nat.even_or_odd (d a) with hev | hodd
  · rw [monomialIndexExponent_apply_even d _ hev]
    show ((Finsupp.equivMapDomain e h.val).subtypeDomain
      (fun a => Even (d a))) ⟨a, hev⟩ = _
    rw [Finsupp.subtypeDomain_apply]
  · rw [monomialIndexExponent_apply_odd d _ hodd]
    have hmem : (⟨a, hodd⟩ : {x : I // Odd (d x)}) ∈ (monomialEquiv e d h).2 ↔
        (Finsupp.equivMapDomain e h.val) a ≠ 0 := by
      simp only [monomialEquiv_apply, monomialEquivForward, Finset.mem_subtype,
        Finset.mem_filter, Finsupp.mem_support_iff]
      exact ⟨fun hh => hh.1, fun hh => ⟨hh, hodd⟩⟩
    have hle : (Finsupp.equivMapDomain e h.val) a ≤ 1 := by
      rw [equivMapDomain_apply e]
      exact h.property (e.symm a) (by simpa using hodd)
    by_cases hz : (Finsupp.equivMapDomain e h.val) a = 0
    · rw [if_neg (fun hh => (hmem.mp hh) hz)]
      exact hz.symm
    · rw [if_pos (hmem.mpr hz)]
      omega
