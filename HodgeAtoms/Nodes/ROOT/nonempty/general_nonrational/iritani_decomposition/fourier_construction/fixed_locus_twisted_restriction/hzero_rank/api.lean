module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_rank
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_smooth_expected_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- An absolute perfect obstruction theory on a stack presented by a smooth
variety has degree-zero homology of rank the dimension of the variety. -/
theorem bigJFixed_hzero_rank (Y : SmoothProjectiveComplexVariety)
    {M : StackOver S} (hM : IsDeligneMumford M.X)
    (v : StackOver.Hom M ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩)
    (hv : v.left.IsFiberwiseEquiv)
    (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory M.toBase hM hS) :
    EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison M.X).inv).obj
        ((DerivedCategory.homologyFunctor _ 0).obj (DerivedCategory.Q.obj E.resolution)))
      (TopologicalSpace.dim Y.over.left) := by
  let D : StackOver S := ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩
  let hD := schemeStack_isDeligneMumford Y.scheme
  let A : RelativeDmCotangentPresentation D.toBase :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hD hS E.presentation.base
  have cmp (f : StackInGroupoids.Hom M.X (schemeStack S)) (hf : v.left.vcomp D.toBase = f)
      (B : RelativeDmCotangentPresentation f) :
      Nonempty ((dmStackDerivedPullback v.left hD hM).obj (A.cotangentObject hD hS) ≅
        B.cotangentObject hM hS) := by
    subst f
    have h := relativeDmCotangent_etale_isIso hD hM hS D.toBase v.left
      (isRepresentableEtale_of_isFiberwiseEquiv v.left hv) A B
    exact ⟨@asIso _ _ _ _ _ h⟩
  obtain ⟨e⟩ := cmp M.toBase (Over.w v) E.presentation
  let Ω := dmBaseDifferentials hD D.toBase
  let H := DerivedCategory.homologyFunctor (DifferentialStackModules M.X) 0
  have hφ : IsIso (H.map E.morphism) := E.isoH0
  have hle (C : Type 2) [Category.{1} C] [Abelian C] [HasDerivedCategory.{1} C] (z : C) :
      ((DerivedCategory.singleFunctor C 0).obj z).IsLE 0 := by infer_instance
  have hd := isIso_homologyFunctor_zero_dmStackDerivedPullback_map v.left hD hM
    (relativeDmCotangent_isLE A hD hS) (hle (DifferentialStackModules D.X) Ω) (dmCotangentToDifferentials (X := D) hD A)
    (isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := D) hD A)
  have hp := isIso_homologyFunctor_zero_dmDegreeZeroPullback v.left hD hM Ω
  let t := asIso (H.map E.morphism) ≪≫ H.mapIso e.symm ≪≫
    @asIso _ _ _ _ _ hd ≪≫
    @asIso _ _ _ _ _ hp ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules M.X) 0).app _
  refine etaleModuleHasRank_of_iso
    ((SheafOfModules.restrictScalars.{1} (structureSheafComparison M.X).inv).mapIso t.symm) ?_
  unfold dmModulePullback
  exact etaleModuleHasRank_modulePullback hD hM v.left Ω _
    (bigJFixed_target_rank Y.structureMap (TopologicalSpace.dim Y.over.left)
      hD (schemeStack_isDeligneMumford S))

end HodgeAtoms
