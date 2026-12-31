module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.super_evaluation

public section

namespace HodgeAtoms

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
  {J : Type*} [Fintype J] [LinearOrder J] (u : J → A) (par : J → ZMod 2)

/-- In a supercommutative algebra, an ordered monomial in homogeneous elements lies in a left ideal
as soon as one of its powers does. -/
theorem sortedMonomial_mem_of_pow_mem
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    (hu : ∀ l, u l ∈ 𝒜 (par l)) (I : Ideal A) (P : J → ℕ) (l : J) (hl : u l ^ P l ∈ I) :
    (((Finset.univ : Finset J).sort (· ≤ ·)).map fun j => u j ^ P j).prod ∈ I := by
  obtain ⟨s, t, hst⟩ := List.append_of_mem
    (a := l) (l := (Finset.univ : Finset J).sort (· ≤ ·)) (by simp)
  rw [hst, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have ht := SetLike.list_prod_map_mem_graded (A := 𝒜) t (fun j => P j • par j)
    (fun j => u j ^ P j) fun j _ => SetLike.pow_mem_graded (P j) (hu j)
  rw [hsc _ _ _ _ (SetLike.pow_mem_graded (P l) (hu l)) ht, ← mul_assoc, ← mul_assoc]
  exact I.mul_mem_left _ hl

/-- Only finitely many coefficient-monomial terms lie outside a left ideal when only finitely many
curve coefficients do and each curve carries finitely many monomials. -/
theorem termFinite_of_coeffFinite
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    {M : Type*} (c_Y : M → A) (hc : ∀ c, c_Y c ∈ 𝒜 0) (a : M → (J → ℕ) → ℂ)
    (hafin : ∀ c, {P | a c P ≠ 0}.Finite) (I : Ideal A) (hcfin : {c | c_Y c ∉ I}.Finite) :
    {p : M × (J → ℕ) | a p.1 p.2 ≠ 0 ∧ c_Y p.1 *
      (((Finset.univ : Finset J).sort (· ≤ ·)).map fun j => u j ^ p.2 j).prod ∉ I}.Finite := by
  refine (hcfin.biUnion fun c _ => (hafin c).image fun P => (c, P)).subset fun p hp => ?_
  have hcm : c_Y p.1 ∉ I := fun h => hp.2 (by
    rw [superEven_commute 𝒜 hsc (hc p.1)]
    exact I.mul_mem_left _ h)
  exact Set.mem_biUnion hcm ⟨p.2, hp.1, rfl⟩

/-- Only finitely many coefficient-monomial terms lie outside a left ideal when the coordinates are
topologically nilpotent, each monomial fixes the degree of its curves, and each degree has finitely
many curve coefficients outside the ideal. -/
theorem termFinite_of_degreeFinite
    (hsc : ∀ (i j : ZMod 2) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j →
      x * y = (-1 : A) ^ (i.val * j.val) * (y * x))
    (hu : ∀ l, u l ∈ 𝒜 (par l))
    {M : Type*} (c_Y : M → A) (hc : ∀ c, c_Y c ∈ 𝒜 0) (a : M → (J → ℕ) → ℂ) (I : Ideal A)
    (hnil : ∀ l, ∃ N : ℕ, ∀ n ≥ N, u l ^ n ∈ I)
    (degC : M → ℤ) (hdeg : ∀ P, ∃ n : ℤ, ∀ c, a c P ≠ 0 → degC c = n)
    (hfin : ∀ n : ℤ, {c | c_Y c ∉ I ∧ degC c = n}.Finite) :
    {p : M × (J → ℕ) | a p.1 p.2 ≠ 0 ∧ c_Y p.1 *
      (((Finset.univ : Finset J).sort (· ≤ ·)).map fun j => u j ^ p.2 j).prod ∉ I}.Finite := by
  classical
  choose N hN using hnil
  choose n hn using hdeg
  have hP : {P : J → ℕ | ∀ l, P l < N l}.Finite :=
    (Set.Finite.pi' fun l => Set.finite_Iio (N l)).subset fun P h l => h l
  refine (hP.biUnion fun P _ => (hfin (n P)).image fun c => (c, P)).subset fun p hp => ?_
  have hsmall : ∀ l, p.2 l < N l := fun l => by
    by_contra h
    exact hp.2 (I.mul_mem_left _ (sortedMonomial_mem_of_pow_mem 𝒜 u par hsc hu I p.2 l
      (hN l _ (not_lt.mp h))))
  have hcm : c_Y p.1 ∉ I := fun h => hp.2 (by
    rw [superEven_commute 𝒜 hsc (hc p.1)]
    exact I.mul_mem_left _ h)
  exact Set.mem_biUnion (x := p.2) hsmall ⟨p.1, ⟨hcm, hn p.2 p.1 hp.1⟩, rfl⟩

end HodgeAtoms
