module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import StacksFrontier.Algebra.Homology.AdjunctionCounitHomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismComposition
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCounit
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.EvaluationConservative
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison
namespace HodgeAtoms.Stack
universe u

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

set_option backward.isDefEq.respectTransparency false in
/-- On each affine étale slice, the counit reconstructs a K-injective complex
with quasi-coherent cohomology from the complex of its sections. -/
theorem affineEtaleSlice_quasiIso_counit
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (I : CochainComplex (SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ n : ℤ, (I.homology n).IsQuasicoherent) :
    let O := structureSheaf X.toSchPseudofunctor
    let K := ((SheafOfModules.overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
    let adj := associatedSheafAdjunction (O.over U) Over.mkIdTerminal
    ∃ hz : (associatedSheafFunctor (O.over U) Over.mkIdTerminal).PreservesZeroMorphisms,
      letI := hz
      QuasiIso ((NatTrans.mapHomologicalComplex adj.counit (ComplexShape.up ℤ)).app K) := by
  intro O K adj
  let F := SheafOfModules.overFunctor.{u+1} O U
  let G := SheafOfModules.evaluation.{u+1} (O.over U) (op (Over.mk (𝟙 U)))
  let L := associatedSheafFunctor (O.over U) Over.mkIdTerminal
  have hF := (sliceModuleRestriction_exact O U).1
  have : PreservesFiniteLimits F := hF.1
  have : PreservesFiniteColimits F := hF.2
  have : PreservesColimits L := adj.leftAdjoint_preservesColimits
  have : L.PreservesMonomorphisms := affineSlice_associatedSheaf_preservesMono X hX U hU
  have : PreservesFiniteLimits L := Functor.preservesFiniteLimits_of_preservesMonomorphisms L
  have : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have : IsIso (associatedSheafAdjunction (O.over U) Over.mkIdTerminal).unit :=
    affineSlice_associatedSheaf_unit_isIso X hX U hU
  refine ⟨inferInstanceAs L.PreservesZeroMorphisms, ?_⟩
  refine Stacks.CategoryTheory.Adjunction.quasiIso_mapHomologicalComplex_counit_app_adjunctionCounitHomology
    (L := L) (G := G) adj K ?_ ?_
  · intro n
    have hc : IsIso (homologyComparison (F ⋙ G) I n) :=
      affineEtaleEvaluation_homologyComparison X U hU I hI hqc n
    rw [homologyComparison_comp] at hc
    have := isIso_homologyComparison_of_exact F I n
    exact IsIso.of_isIso_comp_right (homologyComparison G K n) (G.map (homologyComparison F I n))
  · intro n
    have := isIso_homologyComparison_of_exact F I n
    obtain ⟨p⟩ := affineSlice_qcoh_presentation X hX U hU ((I.homology n).over U)
      (sliceRestriction_isQuasicoherent _ (hqc n) U)
    exact associatedSheafAdjunction_counit_app_isIso_of_presentation (O.over U) Over.mkIdTerminal
      (P := K.homology n) ⟨p.ofIsIso (asIso (homologyComparison F I n)).inv⟩

end HodgeAtoms.Stack
