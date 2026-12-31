module

public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The identification of the derived pullback of the structure sheaf is the localization
comparison at the structure sheaf in degree zero followed by the localization of the
degreewise pullback of the one-term complex and the pullback of the unit. -/
theorem derivedPullbackStructureSheafIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI := (hasAbsoluteLeftDerivedPullback f).choose
    (derivedPullbackStructureSheafIso f).hom =
      (Functor.totalLeftDerivedCounit
        (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))).app
          ((CochainComplex.singleFunctor Y.Modules 0).obj (SheafOfModules.unit Y.ringCatSheaf)) ≫
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (pullback f) (ComplexShape.up ℤ) 0).app
            (SheafOfModules.unit Y.ringCatSheaf)).hom ≫
          (CochainComplex.singleFunctor X.Modules 0).map (pullbackObjUnitIso f).hom) := by
  rfl

end AlgebraicGeometry.Scheme.Modules
