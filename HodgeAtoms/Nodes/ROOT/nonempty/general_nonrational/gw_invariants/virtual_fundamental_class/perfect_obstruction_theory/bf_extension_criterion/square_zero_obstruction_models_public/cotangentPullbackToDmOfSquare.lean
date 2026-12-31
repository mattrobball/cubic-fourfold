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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.totalCechRingedSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import Mathlib.Algebra.Category.Grp.Zero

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


set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pull the cotangent complex back along the source map on the compatible total
Čech sites, then descend it to the small étale site of the primed source. The
result maps to `A'.cotangentObject`, the polynomial-resolution and derived-
descent object defined by `relative_dm_cotangent_object`. -/
def cotangentPullbackToDm (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    Σ K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))),
      K ⟶ A'.cotangentObject hX' hS' := by
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (a : SmoothAtlas Z.toSchPseudofunctor) : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) a
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idZ a.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  letI := derivedSheafLocallySmall R₁
  letI : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X' hX'.isAlgebraicStack A'.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  letI := derivedSheafLocallySmall R₂
  letI : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdX' := stackIdentity_isRepresentable X'
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S'
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
  let p := relativeCechSquareSourceMap hX hX'.isAlgebraicStack
    idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
  let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
    A.base A'.base P.baseMap P.baseComm
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
  let d := relativeCechSquareSourceMap hS hX idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
    hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
  let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
  let F := unboundedTotalDirectImage ε'
  let P₁ := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p)
  let d₁ := ringedToposCotangentComplex.{u + 1} (Ringed d)
  let H := P.totalCechRingedSquare hX hX'.isAlgebraicStack hS hS'
  let k := ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p)
    H.choose_spec.choose
  exact ⟨F.obj (P₁.obj d₁), F.map k⟩

end RelativeDmCotangentPresentationMap


set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the pullback to a Deligne–Mumford test source and the comparison for
a square. Refine the presentations and transport back along the refinement
isomorphism at the test source. -/
def cotangentPullbackToDmOfSquare
    {X S Y Z : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (hY : IsDeligneMumford Y) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ q ≫ h)
    (A : RelativeDmCotangentPresentation p) (B : RelativeDmCotangentPresentation q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    Σ K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))),
      K ⟶ B.cotangentObject hY hZ := by
  let H := relativeDmCotangentCommonRefinement A B g h γ
  let P := H.choose_spec.1.some
  let Q := H.choose_spec.2.choose
  letI : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
  let k := P.cotangentPullbackToDm hX hY hS hZ
  let j := (dmDerivedPullbackIdentityIso Y hY).inv.app (B.cotangentObject hY hZ)
  letI : IsIso (Q.cotangentMap hY hY hZ hZ) :=
    relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hY hZ
  let r := j ≫ Q.cotangentMap hY hY hZ hZ
  letI : IsIso r := by dsimp only [r, j]; infer_instance
  exact ⟨k.1, k.2 ≫ inv r⟩








section

universe w












end





section RingedIsoHelpers

universe w




end RingedIsoHelpers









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
