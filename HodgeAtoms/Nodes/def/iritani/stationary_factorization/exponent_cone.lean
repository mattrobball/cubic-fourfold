module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- An element of a submonoid has finitely many decompositions into nonzero elements, when it has
finitely many decompositions into two elements and there is a rank which is positive on the nonzero
elements. -/
theorem finite_decompositions {G : Type*} [AddCommMonoid G] (A : AddSubmonoid G) (rk : G →+ ℤ)
    (hrk : ∀ y ∈ A, y ≠ 0 → 0 < rk y)
    (hfin : ∀ x ∈ A, {y | y ∈ A ∧ ∃ y' ∈ A, y + y' = x}.Finite) (x : G) (hx : x ∈ A) :
    {fs : List G | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  have hlen : ∀ fs : List G, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → (fs.length : ℤ) ≤ rk fs.sum := by
    intro fs
    induction fs with
    | nil => intro _; simp
    | cons y fs ih =>
      intro h
      have h1 := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      have h2 := hrk y (h y List.mem_cons_self).1 (h y List.mem_cons_self).2
      rw [List.sum_cons, map_add, List.length_cons]
      push_cast
      omega
  have hmem : ∀ fs : List G, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → fs.sum ∈ A := fun fs h =>
    A.list_sum_mem fun y hy => (h y hy).1
  have hsum : ∀ fs : List G, (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → ∀ y ∈ fs, ∃ y' ∈ A, y + y' = fs.sum := by
    intro fs h y hy
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
    refine ⟨(l₁ ++ l₂).sum, hmem _ fun z hz => h z ?_, ?_⟩
    · rcases List.mem_append.mp hz with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
    · rw [List.sum_append, List.sum_append, List.sum_cons, add_left_comm]
  have h1 := (List.finite_length_le ↥(hfin x hx).toFinset (rk x).toNat).image
    (List.map Subtype.val)
  refine h1.subset ?_
  rintro fs ⟨hfs, rfl⟩
  have h2 : ∀ y ∈ fs, y ∈ (hfin _ hx).toFinset := fun y hy =>
    (Set.Finite.mem_toFinset _).mpr ⟨(hfs y hy).1, hsum fs hfs y hy⟩
  refine ⟨fs.attach.map fun y => ⟨y.1, h2 y.1 y.2⟩, ?_, ?_⟩
  · show (fs.attach.map _).length ≤ _
    rw [List.length_map, List.length_attach]
    have := hlen fs hfs
    omega
  · rw [List.map_map]
    exact List.attach_map_subtype_val fs

variable {N J : Type*} [AddCommGroup N]

/-- The exponents of the stationary phase expansion: a class in the submonoid `D`, a power `n` of
the inverse of the equivariant parameter and a monomial, with the bound `0 ≤ 3 n + a + 2 b` where `a`
and `b` are the exponents of the variables `s` and `ε`. -/
def heatCone (D : AddSubmonoid N) (s ε : J) : AddSubmonoid ((N × ℤ) × (J →₀ ℕ)) where
  carrier := {g | g.1.1 ∈ D ∧ 0 ≤ 3 * g.1.2 + g.2 s + 2 * g.2 ε}
  zero_mem' := ⟨D.zero_mem, le_of_eq rfl⟩
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨D.add_mem h1 h3, ?_⟩
    show 0 ≤ 3 * (a.1.2 + b.1.2) + ((a.2 s + b.2 s : ℕ) : ℤ) + 2 * ((a.2 ε + b.2 ε : ℕ) : ℤ)
    push_cast
    omega

theorem mem_heatCone (D : AddSubmonoid N) (s ε : J) (g : (N × ℤ) × (J →₀ ℕ)) :
    g ∈ heatCone D s ε ↔ g.1.1 ∈ D ∧ 0 ≤ 3 * g.1.2 + g.2 s + 2 * g.2 ε := by
  rfl

/-- The rank on the exponents of the stationary phase expansion. -/
def heatRank (am : N →+ ℤ) (ε : J) : (N × ℤ) × (J →₀ ℕ) →+ ℤ where
  toFun g := am g.1.1 + 2 * g.1.2 + (g.2.degree : ℕ) + 2 * g.2 ε
  map_zero' := by simp
  map_add' a b := by
    show am (a.1.1 + b.1.1) + 2 * (a.1.2 + b.1.2) + (((a.2 + b.2).degree : ℕ) : ℤ) +
      2 * ((a.2 ε + b.2 ε : ℕ) : ℤ) = _
    rw [map_add, map_add]
    push_cast
    ring

theorem heatRank_apply (am : N →+ ℤ) (ε : J) (g : (N × ℤ) × (J →₀ ℕ)) :
    heatRank am ε g = am g.1.1 + 2 * g.1.2 + (g.2.degree : ℕ) + 2 * g.2 ε := by
  rfl

theorem heatRank_pos (D : AddSubmonoid N) (am : N →+ ℤ) (ham : ∀ d ∈ D, d ≠ 0 → 0 < am d)
    (s ε : J) (g : (N × ℤ) × (J →₀ ℕ)) (hg : g ∈ heatCone D s ε) (hg0 : g ≠ 0) :
    0 < heatRank am ε g := by
  obtain ⟨h1, h2⟩ := (mem_heatCone D s ε g).mp hg
  have h3 : 0 ≤ am g.1.1 := by
    by_cases h : g.1.1 = 0
    · rw [h, map_zero]
    · exact (ham _ h1 h).le
  have h4 : g.2 s ≤ g.2.degree := Finsupp.le_degree s g.2
  rw [heatRank_apply]
  by_contra hle
  have h5 : g.2.degree = 0 := by omega
  have h6 : g.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp h5
  have h7 : g.1.1 = 0 := by
    by_contra h
    have := ham _ h1 h
    omega
  have h8 : g.2 s = 0 := by omega
  have h9 : g.2 ε = 0 := by rw [h6]; rfl
  exact hg0 (Prod.ext (Prod.ext h7 (show g.1.2 = 0 by omega)) h6)

/-- Only finitely many monomials lie below a given monomial. -/
theorem finsupp_le_finite_heat (m : J →₀ ℕ) : Set.Finite (Set.Iic m) := by
  classical
  have hsub : (Set.Iic m : Set (J →₀ ℕ)) ⊆
      Prod.fst '' ((Finset.antidiagonal m) : Set ((J →₀ ℕ) × (J →₀ ℕ))) := by
    intro m₁ hm₁
    have hsum : m₁ + (m - m₁) = m := by
      ext j
      have hj : m₁ j ≤ m j := hm₁ j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    exact ⟨(m₁, m - m₁), Finset.mem_antidiagonal.mpr hsum, rfl⟩
  exact Set.Finite.subset ((Finset.finite_toSet _).image Prod.fst) hsub

theorem heatCone_finite (D : AddSubmonoid N) (am : N →+ ℤ) (ham : ∀ d ∈ D, d ≠ 0 → 0 < am d)
    (hDfin : ∀ n : ℤ, {d | d ∈ D ∧ am d ≤ n}.Finite) (s ε : J) :
    ∀ x ∈ heatCone D s ε, {fs : List ((N × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ heatCone D s ε ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  refine finite_decompositions _ (heatRank am ε) (heatRank_pos D am ham s ε) fun x _ => ?_
  have h1 : ((({d | d ∈ D ∧ am d ≤ am x.1.1} ×ˢ Set.Icc (-(x.2 s + 2 * x.2 ε : ℤ))
      (x.1.2 + (x.2 s + 2 * x.2 ε))) ×ˢ Set.Iic x.2 : Set ((N × ℤ) × (J →₀ ℕ)))).Finite :=
    (Set.Finite.prod (Set.Finite.prod (hDfin _) (Set.finite_Icc _ _)) (finsupp_le_finite_heat x.2))
  refine h1.subset ?_
  rintro y ⟨hy, y', hy', rfl⟩
  obtain ⟨hy1, hy2⟩ := (mem_heatCone D s ε y).mp hy
  obtain ⟨hy1', hy2'⟩ := (mem_heatCone D s ε y').mp hy'
  have h3 : 0 ≤ am y'.1.1 := by
    by_cases h : y'.1.1 = 0
    · rw [h, map_zero]
    · exact (ham _ hy1' h).le
  refine ⟨⟨⟨hy1, ?_⟩, ?_, ?_⟩, fun j => Nat.le_add_right (y.2 j) (y'.2 j)⟩
  · show am y.1.1 ≤ am (y.1.1 + y'.1.1)
    rw [map_add]
    omega
  · show -(((y.2 s + y'.2 s : ℕ) : ℤ) + 2 * ((y.2 ε + y'.2 ε : ℕ) : ℤ)) ≤ y.1.2
    push_cast
    omega
  · show y.1.2 ≤ y.1.2 + y'.1.2 + (((y.2 s + y'.2 s : ℕ) : ℤ) + 2 * ((y.2 ε + y'.2 ε : ℕ) : ℤ))
    push_cast
    omega

end HodgeAtoms
