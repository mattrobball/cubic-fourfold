module

public meta import HodgeAtoms.Blueprint.Attr

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PerfectChernProperties
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DerivedChernClasses
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.BabyCaseTensor
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.AlongAnIsomorphism

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- If the derived pullback of an object along an isomorphism of schemes has defined
Chern classes, so does the object: pull back once more along the inverse isomorphism,
identify the composite derived pullback with the derived pullback along the identity
by `inv φ ≫ φ = 𝟙`, and use that derived pullback along the identity is the identity. -/
theorem definedOfPullIso {Y P : Scheme.{u}} (φ : Y ⟶ P) [IsIso φ]
    (F : DerivedCategory P.Modules)
    (h : HasDefinedChernClasses ((derivedPullback φ.toLRSHom.toShHom).obj F)) :
    HasDefinedChernClasses F := by
  have h1 := h.derivedPullback (inv φ)
  have ecomp := derivedPullbackCompIsoOfScheme (inv φ) φ F
  have hid : (inv φ ≫ φ).toLRSHom.toShHom = 𝟙 P.toRingedSpace := by
    rw [IsIso.inv_hom_id]
    rfl
  have e2 : (derivedPullback (inv φ ≫ φ).toLRSHom.toShHom).obj F ≅ F :=
    (eqToIso
      (Cohomology.DerivedPullbackAlongIso.derivedPullback_eq_of_eq hid)).app F ≪≫
      (Cohomology.DerivedPullbackAlongIso.derivedPullbackIdIso P.toRingedSpace).app F
  exact hasDefinedChernClasses_of_iso h1 (ecomp ≪≫ e2)

end HodgeAtoms.SchemeGRR
