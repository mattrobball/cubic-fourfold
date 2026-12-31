module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (hasAbsoluteLeftDerivedPullback f).choose

/-- The structure sheaf as a Zariski module complex concentrated in degree zero. -/
abbrev derivedStructureSheaf (X : Scheme.{u}) : DerivedCategory X.Modules :=
  (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)

/-- The canonical identification of the derived pullback of the structure sheaf with
the structure sheaf of the source, computed on the free rank-one module. -/
def derivedPullbackStructureSheafIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    L[f].obj (derivedStructureSheaf Y) ≅ derivedStructureSheaf X := by
  let OY := SheafOfModules.unit Y.ringCatSheaf
  let K := (CochainComplex.singleFunctor Y.Modules 0).obj OY
  let comparison := α[f].app K
  letI : IsIso comparison := (hasAbsoluteLeftDerivedPullback f).choose_spec.2
  let singleComparison := HomologicalComplex.singleMapHomologicalComplex
    (pullback f) (ComplexShape.up ℤ) 0
  exact asIso comparison ≪≫ DerivedCategory.Q.mapIso
    (singleComparison.app OY ≪≫ (CochainComplex.singleFunctor X.Modules 0).mapIso
      (pullbackObjUnitIso f))

/-- The derived adjunction unit on the structure sheaf, using its canonical
identification after derived pullback. -/
@[blueprint "scheme_derived_structure_sheaf_unit"]
def derivedStructureSheafUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    derivedStructureSheaf Y ⟶ R[f].obj (derivedStructureSheaf X) :=
  (derivedAdjunction f).unit.app (derivedStructureSheaf Y) ≫
    R[f].map (derivedPullbackStructureSheafIso f).hom

end AlgebraicGeometry.Scheme.Modules
