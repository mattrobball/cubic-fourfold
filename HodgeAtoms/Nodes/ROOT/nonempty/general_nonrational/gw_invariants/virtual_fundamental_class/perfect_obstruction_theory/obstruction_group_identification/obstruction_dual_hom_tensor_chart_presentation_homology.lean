module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.affine_etale_slice_homology_qcoh
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismComposition
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCounit
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import TauCeti.CategoryTheory.Abelian.Exact

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison
namespace HodgeAtoms.Stack
universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

theorem affineSlice_qcoh_of_derived_model
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (I : CochainComplex (SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor)) ℤ)
    (E : CochainComplex (SheafOfModules.{u+1} ((structureSheaf X.toSchPseudofunctor).over U)) ℤ)
    (hE : ∀ j, (E.X j).IsQuasicoherent)
    (e : DerivedCategory.Q.obj
      (((SheafOfModules.overFunctor (structureSheaf X.toSchPseudofunctor) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I) ≅ DerivedCategory.Q.obj E) (n : ℤ) :
    ((I.homology n).over U).IsQuasicoherent := by
  let O := structureSheaf X.toSchPseudofunctor
  let F := SheafOfModules.overFunctor.{u+1} O U
  let K := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have hF := (sliceModuleRestriction_exact O U).1
  have : PreservesFiniteLimits F := hF.1
  have : PreservesFiniteColimits F := hF.2
  have := isIso_homologyComparison_of_exact F I n
  let A := SheafOfModules.{u+1} (O.over U)
  let j : E.homology n ≅ (I.homology n).over U :=
    ((DerivedCategory.homologyFunctorFactors A n).app E).symm ≪≫
      (DerivedCategory.homologyFunctor A n).mapIso e.symm ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app K ≪≫
      asIso (homologyComparison F I n)
  obtain ⟨⟨q⟩⟩ := affineEtaleSlice_homology_qcoh X hX U hU E hE n
  exact (q.ofIsIso j.hom).isQuasicoherent

end HodgeAtoms.Stack
