module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The residue field at a closed point of a scheme locally of finite type over an
algebraically closed field is isomorphic to the base field. -/
@[blueprint "closed_point_residue_field_equiv_base"]
theorem closed_point_residue_field_equiv_base
    {X : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
    (p : X ⟶ Spec (CommRingCat.of K)) [AlgebraicGeometry.LocallyOfFiniteType p]
    {x : X} (hx : IsClosed ({x} : Set X)) :
    Nonempty (IsLocalRing.ResidueField (X.presheaf.stalk x) ≃+* K) := by
  letI : Algebra K (X.residueField x) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have h := Stacks.AlgebraicGeometry.bijective_algebraMap_residueField_of_isClosed p x hx
  let e : K ≃ₐ[K] X.residueField x := AlgEquiv.ofBijective (Algebra.ofId K _) h
  exact ⟨e.toRingEquiv.symm⟩

end HodgeAtoms
