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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient

@[expose] public noncomputable section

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


set_option maxHeartbeats 1600000 in
/-- Pull back the relative complex to the test scheme using the triangle
`T → X → S`. The pullback object only uses the map on the closed subscheme. -/
def squareZeroTestCotangentPullback
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T : Scheme.{u}} (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (g ≫ p))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    let hT : IsDeligneMumford (schemeStack T) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    Σ K : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)),
      K ⟶ C.cotangentObject hT hS :=
  cotangentPullbackToDmOfSquare (Y := schemeStack T) hX hS
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
    hS p (g ≫ p) g (𝟙 _) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Take the pullback object and comparison to the cotangent object of `C` from
`squareZeroTestCotangentPullback`. Compose that comparison with the inverse
identity-pullback isomorphism at the cotangent object of `C` and the descent
map to the cotangent object of `B` for the square with identity on the `T` side. -/
def squareZeroCotangentComparison
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (g ≫ p))
    (B : RelativeDmCotangentPresentation (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    let hT : IsDeligneMumford (schemeStack T) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let hT' : IsDeligneMumford (schemeStack T') :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T')
    Σ K : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)),
      K ⟶ B.cotangentObject hT hT'.isAlgebraicStack := by
  let hT : IsDeligneMumford (schemeStack T) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
  let hT' : IsDeligneMumford (schemeStack T') :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T')
  let k := squareZeroTestCotangentPullback hX hS p g A C
  let e := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ
  let c := RelativeDmCotangentDescent hT hT hS hT'.isAlgebraicStack
    (g ≫ p) (schemeStackMap i) (𝟙 _) h' e C B
  exact ⟨k.1, k.2 ≫ (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app
    (C.cotangentObject hT hS) ≫ c.val⟩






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

local notation "schemeMapToEtaleRingedTopos" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max => (schemeMapToEtaleRingedTopos i).structureMap


section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers




set_option maxHeartbeats 1600000 in
/-- The obstruction class of the fixed lifting diagram. Its source is the derived
pullback along `g` of the relative cotangent object of `p`, equipped with its
cotangent map to the relative cotangent object of `g ≫ p`. The square comparison
maps this pullback to the relative cotangent object of `i`; lower truncation and
the conormal identification then give the obstruction morphism. -/
def squareZeroObstructionClass
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (g ≫ p))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    (squareZeroTestCotangentPullback hX hS p g A C).1 ⟶
      ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (EtaleRing T)) 0).obj
        (cotangentKernelInQuotientRing.{u + 1} (EtaleStructureMap i)))⟦(1 : ℤ)⟧ :=
  let L := dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')
  (squareZeroCotangentComparison hX hS i p g h' γ A C B).2 ≫
    (schemeCotangentPresentationIso i B).inv ≫
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app L ≫
    (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i) (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom





section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
