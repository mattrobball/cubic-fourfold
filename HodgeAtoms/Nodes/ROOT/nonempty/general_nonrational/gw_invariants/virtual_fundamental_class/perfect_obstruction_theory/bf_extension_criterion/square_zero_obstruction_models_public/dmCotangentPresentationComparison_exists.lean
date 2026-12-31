module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentationCotangentBaseChange_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pullback_conservative
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map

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









section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]









end





section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison from the small étale cotangent complex between Deligne–Mumford stacks
to the complex descended from a compatible presentation. It is the derived adjoint
transpose of cotangent base change along the square of augmented ringed topoi. -/
theorem dmCotangentPresentationComparison_exists
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (B : RelativeDmCotangentPresentation (X := X) (S := S) f)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    ∃ e : dmEtaleCotangentComplex f hX hS ≅ B.cotangentObject hX hS.isAlgebraicStack,
      let idT : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
      let idT' : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
      let hIdT := stackIdentity_isRepresentable X
      let hIdT' := stackIdentity_isRepresentable S
      let g := inducedEtaleRingedToposMorphism f hS hX
      let cell : f ≫ idT' ≅ idT ≫ f :=
        Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f ≪≫
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
      let d := presentationCechMap hX hS.isAlgebraicStack B
      let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
      let ε := relativeCotangentAugmentation hX.isAlgebraicStack idT hIdT B.source hX
      let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idT' hIdT' B.base hS
      let diagram := representedSmoothCech X hX.isAlgebraicStack B.source
      letI := cechSiteHasDerivedCategory diagram
      ∃ (qAux : _ ⟶ _)
          (points : relativeCechSquareHasPoints hS.isAlgebraicStack hX.isAlgebraicStack
            idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm d qAux)
          (δ : Sheaf.RingedToposMorphism.Iso (ε'.comp φ) (g.comp ε))
          (δ' : Sheaf.RingedToposMorphism.Iso (g.comp ε) (ε'.comp φ)),
        δ'.toGeometricIso.alpha = δ.toGeometricIso.alpha.symm ∧
        relativeCechSquareAugmentationOnRepresentables hS hX
          hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
          B.base B.source B.chartMap B.chartComm points δ ∧
        e.hom = ringedToposCotangentAugmentationMate.{u + 1} g φ ε' ε
          δ' := by
  let idT : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idT' : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let hIdT := stackIdentity_isRepresentable X
  let hIdT' := stackIdentity_isRepresentable S
  let g := inducedEtaleRingedToposMorphism f hS hX
  let cell : f ≫ idT' ≅ idT ≫ f :=
    Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let d := presentationCechMap hX hS.isAlgebraicStack B
  let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack idT hIdT B.source hX
  let ε' := relativeCotangentAugmentation hS.isAlgebraicStack idT' hIdT' B.base hS
  let diagram := representedSmoothCech X hX.isAlgebraicStack B.source
  letI := cechSiteHasDerivedCategory diagram
  obtain ⟨qAux, points⟩ := relativeCechSquareSourceMap_hasPoints hS.isAlgebraicStack
    hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell B.base B.source B.chartMap B.chartComm
  obtain ⟨δ, hδ⟩ := relativeCechSquareAugmentationComparison_exists hS hX
    hS.isAlgebraicStack hX.isAlgebraicStack idT' idT hIdT' hIdT f f cell
    B.base B.source B.chartMap B.chartComm
    points
  let δ' := ringedToposIsoSymm δ
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε).derivedAdj
  have hbc : IsIso (ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ') :=
    dmPresentationAugmentationCotangentBaseChange_isIso hX hS f B qAux points δ δ'
      (ringedToposIsoSymm_alpha δ) hδ
  have hcounit : IsIso (adj.counit.app (ringedToposCotangentComplex.{u + 1} φ)) :=
    relativeDmCotangentDescent_counit_isIso B hX hS.isAlgebraicStack
  have hrefl : (Sheaf.ringedToposTotalLeftPullback _ _ ε).ReflectsIsomorphisms :=
    relativeDmCotangentPullback_reflectsIsomorphisms hX B.source
  have hm : IsIso (ringedToposCotangentAugmentationMate.{u + 1} g φ ε' ε δ') := by
    let m := ringedToposCotangentAugmentationMate.{u + 1} g φ ε' ε δ'
    have h1 : (adj.homEquiv _ _).symm m = ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ' := by
      show (adj.homEquiv _ _).symm (ringedToposCotangentAugmentationMate.{u + 1} g φ ε' ε δ') = _
      rw [HodgeAtoms.Stack.ringedToposCotangentAugmentationMate_def]
      exact (adj.homEquiv _ _).symm_apply_apply _
    rw [Adjunction.homEquiv_counit] at h1
    have h2 : (Sheaf.ringedToposTotalLeftPullback _ _ ε).map m =
        ringedToposCotangentBaseChange.{u + 1} g φ ε' ε δ' ≫
          inv (adj.counit.app (ringedToposCotangentComplex.{u + 1} φ)) := by
      rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have : IsIso ((Sheaf.ringedToposTotalLeftPullback _ _ ε).map m) := by
      rw [h2]; infer_instance
    exact isIso_of_reflects_iso m (Sheaf.ringedToposTotalLeftPullback _ _ ε)
  refine ⟨asIso (ringedToposCotangentAugmentationMate.{u + 1} g φ ε' ε δ'), ?_⟩
  intros
  exact ⟨qAux, points, δ, δ', ringedToposIsoSymm_alpha δ, hδ, asIso_hom _⟩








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
