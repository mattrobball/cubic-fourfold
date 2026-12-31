module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.Concepts.cech_cotangent_cochain_split.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.levelwise_smooth
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.simplicial_smooth_cotangent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.smooth_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent.api.ofRingedTopos_eq_unboundedTotalDirectImage_obj

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

set_option backward.isDefEq.respectTransparency false in
/-- The smooth relative complex has no negative homology after descent. -/
theorem affineObstruction_smooth_ge
    {X : StackInGroupoids.{u}} {U : Scheme.{u}} {f : StackInGroupoids.Hom X (schemeStack U)}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (hf : IsRepresentableWith (HoldsViaSome @Smooth) f) :
    (A.cotangentObject hX (schemeStack_isAlgebraicStack U)).IsGE 0 := by
  obtain ⟨hSm, hlift⟩ := affineObstruction_smooth_lift A hf
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let models := relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source
  let diagram : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf diagram)
  let M := SheafOfModules.{u + 1} R
  letI := derivedSheafLocallySmall R
  letI : HasDerivedCategory.{u + 1} M :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M))
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
  letI := _root_.Child1 ε
  let t := smoothAtlasCechMap f hX.isAlgebraicStack (schemeStack_isAlgebraicStack U)
    A.base A.source A.chartMap A.chartComm
  let φ := SimplicialSpaceEtaleSite.ringedToposMorphism t
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism t)
  have h := (simplicial_smooth_cotangent_comparison t
    (smoothAtlasCechMap_smooth f hX.isAlgebraicStack hSm A.base A.source A.chartMap A.chartComm hlift)).1
  have := isGE_of_augmentationChooseIsIso φ h
  change (relativeCotangentDescentObject.ofRingedTopos φ ε).IsGE 0
  refine (congrArg (fun L => DerivedCategory.IsGE L 0)
    (relativeCotangentDescentObject.ofRingedTopos_eq_unboundedTotalDirectImage_obj φ ε)).mpr ?_
  exact isGE_unboundedTotalDirectImage_obj.{u+1,u+1,u+1} ε _ 0

end HodgeAtoms.Stack
