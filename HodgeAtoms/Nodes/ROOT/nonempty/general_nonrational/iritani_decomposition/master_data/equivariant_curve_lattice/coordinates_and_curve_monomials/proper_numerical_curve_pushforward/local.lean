module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.local

/-- With `Order.height` (the dimension of the point closure) as the weight, a basis
one-cycle pushes forward to zero if the image loses dimension and to the residue-degree
multiple of the image generator if it has dimension one. An infinite residue degree
contributes zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.local"]
theorem localPushforward {V W : Scheme} (f : V ⟶ W) [IsProper f] :
    letI : DecidableEq V := Classical.decEq _
    letI : DecidableEq W := Classical.decEq _
    (∀ x : V, Order.height x = 1 →
        (Order.height (f x) ≠ 1 →
          AlgebraicCycle.map f (fun x : V => Order.height x)
            (fun y : W => Order.height y)
            (Function.locallyFinsuppWithin.single x (1 : ℤ)) = 0) ∧
        (Order.height (f x) = 1 →
          AlgebraicCycle.map f (fun x : V => Order.height x)
            (fun y : W => Order.height y)
            (Function.locallyFinsuppWithin.single x (1 : ℤ)) =
          Function.locallyFinsuppWithin.single (f x) (f.residueDegree x : ℤ))) := by
  classical
  intro x hx
  have hmap : AlgebraicCycle.map f (fun x : V => Order.height x)
      (fun y : W => Order.height y) (Function.locallyFinsuppWithin.single x (1 : ℤ)) =
      Function.locallyFinsuppWithin.single (f x)
        (AlgebraicCycle.mapCoeff f (fun x : V => Order.height x)
          (fun y : W => Order.height y) x : ℤ) := by
    ext y
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, finsum_eq_single _ x]
    · by_cases hy : y = f x
      · subst y
        have hmem : x ∈ f.base ⁻¹' {f x} := rfl
        simp [hmem]
      · have hmem : x ∉ f.base ⁻¹' {y} := fun h => hy h.symm
        simp [hmem, hy]
    · intro z hz
      simp [hz]
  constructor
  · intro h
    rw [hmap]
    simp [AlgebraicCycle.mapCoeff, hx, Ne.symm h]
  · intro h
    rw [hmap]
    simp [AlgebraicCycle.mapCoeff, hx, h]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.proper_numerical_curve_pushforward.local
