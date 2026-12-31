module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalCotangent_isLE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomology_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))



set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor


namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]









end

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)




section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers








set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p

section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf τ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]



end

section

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end




section DerivedDifference

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end DerivedDifference

section TopDegreePullback

universe w

open CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]




end TopDegreePullback





section DmDiagonal

set_option quotPrecheck false in
local notation "DmRing" W:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor W)



set_option maxHeartbeats 1800000 in
/-- The normalized diagonal comparison in derived cohomology, obtained from
the polynomial class formula by the homology comparisons for localization. -/
def dmEtaleDiagonalHomologyIso
    {W V : StackInGroupoids.{u}}
    (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W)))] :
    (DerivedCategory.homologyFunctor _ 0).obj (dmEtaleCotangentComplex q hW hV) ≅
      (DerivedCategory.homologyFunctor _ (-1)).obj
        (dmEtaleCotangentComplex
          (X := W) (S := twoFibreProductStack q q) (StackDiagonal q) hW hD) := by
  let M := SheafOfModules.{u + 1} (ringCatSheaf (DmRing W))
  let f := inducedEtaleRingedToposMorphism q hV hW
  let d := inducedEtaleRingedToposMorphism
    (X := twoFibreProductStack q q) (X' := W) (StackDiagonal q) hD hW
  let C := cotangentCochainComplexOfSheafMap.{u + 1} f.structureMap
  let D := cotangentCochainComplexOfSheafMap.{u + 1} d.structureMap
  let e := (dmEtaleDiagonalHomology_existsUnique hW hV q hq hD).exists.choose
  exact (DerivedCategory.homologyFunctorFactors M 0).app C ≪≫
    e ≪≫ ((DerivedCategory.homologyFunctorFactors M (-1)).app D).symm


set_option maxHeartbeats 2000000 in
/-- For a test scheme, the comparison of top cohomology on the small étale
site is the ordinary pullback of the polynomial diagonal comparison,
transported through the two derived pullback comparisons. -/
def dmEtaleTestDiagonalHomologyIso
    {W V : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (q : StackInGroupoids.Hom W V) (hq : HasSeparatedUnramifiedDiagonal q)
    (hD : IsDeligneMumford (twoFibreProductStack q q))
    {T : Scheme.{u}} (g : Rep T ⟶ W.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (DmRing W)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    let F := dmStackDerivedPullback g hW (SchemeDM T)
    (DerivedCategory.homologyFunctor _ 0).obj (F.obj (dmEtaleCotangentComplex q hW hV)) ≅
      (DerivedCategory.homologyFunctor _ (-1)).obj
        (F.obj (dmEtaleCotangentComplex
          (X := W) (S := twoFibreProductStack q q) (StackDiagonal q) hW hD)) := by
  let F := inducedEtaleRingedToposMorphism (X := W) (X' := schemeStack T) g hW (SchemeDM T)
  let f := inducedEtaleRingedToposMorphism q hV hW
  let L := dmEtaleCotangentComplex q hW hV
  let D := dmEtaleCotangentComplex
    (X := W) (S := twoFibreProductStack q q) (StackDiagonal q) hW hD
  let e := dmEtaleDiagonalHomologyIso hW hV q hq hD
  exact derivedPullbackTopHomologyIso F L 0 (ringedToposCotangentComplex_isLE f) ≪≫
    (Sheaf.modulePullback _ _ F).mapIso e ≪≫
    (derivedPullbackTopHomologyIso F D (-1) (dmEtaleDiagonalCotangent_isLE hW q hq hD)).symm

end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
