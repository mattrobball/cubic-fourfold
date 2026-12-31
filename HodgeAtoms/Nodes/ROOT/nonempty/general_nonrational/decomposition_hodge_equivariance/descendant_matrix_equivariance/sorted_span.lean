module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.sorted_products

public section
namespace HodgeAtoms

/-- The complex span of the ordered monomials of a supercommuting family
is closed under multiplication, including for families with values in a product. -/
theorem mul_mem_sortedProd_span {K A : Type} [LinearOrder K] [Ring A] [Algebra ℂ A]
    {p : K → ZMod 2} (V : K → A)
    (hs : ∀ a b, V a * V b =
      (if p a = 1 ∧ p b = 1 then (-1 : ℤˣ) else 1) • (V b * V a))
    (x y : A) :
    let M := Submodule.span ℂ (Set.range (fun n : K →₀ ℕ =>
      (n.support.sort.map fun i => V i ^ n i).prod))
    x ∈ M → y ∈ M → x * y ∈ M := by
  intro M hx hy
  refine Submodule.span_induction₂ (p := fun u v _ _ => u * v ∈ M)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    rw [sortedProd_mul_sortedProd hs m n]
    have hmem : ((m + n).support.sort.map fun i => V i ^ (m + n) i).prod ∈ M :=
      Submodule.subset_span ⟨m + n, rfl⟩
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ TauCeti.koszulExponent p m n) with h | h
    · rwa [h, one_smul]
    · simpa only [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] using M.neg_mem hmem
  · intro u _
    rw [zero_mul]
    exact M.zero_mem
  · intro u _
    rw [mul_zero]
    exact M.zero_mem
  · intro u v w _ _ _ hu hv
    rw [add_mul]
    exact M.add_mem hu hv
  · intro u v w _ _ _ hv hw
    rw [mul_add]
    exact M.add_mem hv hw
  · intro c u v _ _ h
    rw [smul_mul_assoc]
    exact M.smul_mem c h
  · intro c u v _ _ h
    rw [mul_smul_comm]
    exact M.smul_mem c h

end HodgeAtoms
