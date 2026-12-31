module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `dmEtaleDiagonalHomologyIso`. -/
theorem dmEtaleDiagonalHomologyIso_def
    {W V : StackInGroupoids.{u}}
    (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W)))] :
    let M := SheafOfModules.{u + 1} (ringCatSheaf (DmRing W))
    let f := inducedEtaleRingedToposMorphism q hV hW
    let d := inducedEtaleRingedToposMorphism
      (X := twoFibreProductStack q q) (X' := W) (StackDiagonal q) hD hW
    let C := cotangentCochainComplexOfSheafMap.{u + 1} f.structureMap
    let D := cotangentCochainComplexOfSheafMap.{u + 1} d.structureMap
    let e := (dmEtaleDiagonalHomology_existsUnique hW hV q hq hD).exists.choose
    dmEtaleDiagonalHomologyIso hW hV q hq hD =
      (DerivedCategory.homologyFunctorFactors M 0).app C ≪≫
        e ≪≫ ((DerivedCategory.homologyFunctorFactors M (-1)).app D).symm := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `dmEtaleTestDiagonalHomologyIso`. -/
theorem dmEtaleTestDiagonalHomologyIso_def
    {W V : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T : Scheme.{u}} (g : Rep T ⟶ W.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    let F := inducedEtaleRingedToposMorphism (X := W) (X' := schemeStack T) g hW (SchemeDM T)
    let f := inducedEtaleRingedToposMorphism q hV hW
    let L := dmEtaleCotangentComplex q hW hV
    let D := dmEtaleCotangentComplex
      (X := W) (S := twoFibreProductStack q q) (StackDiagonal q) hW hD
    let e := dmEtaleDiagonalHomologyIso hW hV q hq hD
    dmEtaleTestDiagonalHomologyIso hW hV q hq hD g =
      derivedPullbackTopHomologyIso F L 0 (ringedToposCotangentComplex_isLE f) ≪≫
        (Sheaf.modulePullback _ _ F).mapIso e ≪≫
        (derivedPullbackTopHomologyIso F D (-1) (dmEtaleDiagonalCotangent_isLE hW q hq hD)).symm := by
  rfl

end HodgeAtoms.Stack
