module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution_public.weightTorus

/-!
# The map from the degree-zero bundle of a moving presentation
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- The map from the degree-zero bundle to the complex is given by any map of complexes from the
bundle in degree zero which is the identity in degree zero. -/
theorem MovingTwoTermPresentation.degreeZeroToComplex_eq {k : Type u} [Field k]
    {F : FppfSliceStack (Spec (CommRingCat.of k))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (R : MovingTwoTermPresentation F hF K)
    (j : (CochainComplex.singleFunctor (DifferentialStackModules (OnBase F).X) 0).obj
      (R.bundles.complex.X 0) ⟶ R.bundles.complex)
    (hj : j.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (R.bundles.complex.X 0)).hom) :
    R.degreeZeroToComplex =
      DerivedCategory.Q.map j ≫ R.bundles.iso.hom ≫ R.weights.movingIncl := by
  have h : R.degreeZeroInclusion = j := by
    apply HomologicalComplex.from_single_hom_ext
    refine Eq.trans ?_ hj.symm
    simp [MovingTwoTermPresentation.degreeZeroInclusion]
  rw [← h]
  rfl

end HodgeAtoms
