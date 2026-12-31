module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
public import StacksFrontier.Homology.ExtendScalars.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_restriction
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismComposition
import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.HomologyComparisonCounit
import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.LocalNature
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison
namespace HodgeAtoms.Stack
universe u

attribute [local instance high]
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

set_option backward.isDefEq.respectTransparency false in
/-- Sections of a K-injective complex with quasi-coherent cohomology commute
with flat extension of scalars along an arrow of affine étale objects. -/
theorem affineEtaleEvaluation_flat_baseChange
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ U)
    (hU : IsAffineEtaleObject U) (hV : IsAffineEtaleObject V)
    [IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op U))]
    [IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op V))]
    (hf : ((structureSheaf X.toSchPseudofunctor).obj.map f.op).hom.Flat)
    (I : CochainComplex (SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor)) ℤ)
    (hI : I.IsKInjective) (hqc : ∀ n : ℤ, (I.homology n).IsQuasicoherent) :
    let O := structureSheaf X.toSchPseudofunctor
    let G := SheafOfModules.evaluation.{u+1} O (op U)
    let H := SheafOfModules.evaluation.{u+1} O (op V)
    let L := ModuleCat.extendScalars.{u+1,u+1,u+1}
      (R := O.obj.obj (op U)) (S := O.obj.obj (op V)) (O.obj.map f.op).hom
    ∃ g : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ⟶
          (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj I, QuasiIso g := by
  intro O G H L
  let R : Type (u+1) := O.obj.obj (op U)
  let S : Type (u+1) := O.obj.obj (op V)
  let φ : R →+* S := (O.obj.map f.op).hom
  let adj := ModuleCat.extendRestrictScalarsAdj.{u+1,u+1,u+1} (R := R) (S := S) φ
  let α : G ⋙ L ⟶ H :=
    { app := fun M => (adj.homEquiv _ _).symm (M.val.map f.op)
      naturality := by
        intro M N g
        apply (adj.homEquiv _ _).injective
        change adj.homEquiv _ _ (L.map (G.map g) ≫ _) =
          adj.homEquiv _ _ (_ ≫ H.map g)
        rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (g.val.naturality f.op).symm }
  have : PreservesFiniteLimits L := Stacks.extendScalars_preservesFiniteLimits_of_flat'.{u+1,u+1} φ hf
  have : PreservesColimits L := adj.leftAdjoint_preservesColimits
  have hα (n : ℤ) : IsIso (α.app (I.homology n)) := by
    exact affineEtaleRestriction_adjoint_isIso X hX f hU hV (I.homology n) (hqc n)
  refine ⟨(NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I, ⟨fun n =>
    (quasiIsoAt_iff_isIso_homologyMap _ n).mpr ?_⟩⟩
  have hG : IsIso (homologyComparison G I n) :=
    affineEtaleEvaluation_homologyComparison X U hU I hI hqc n
  have hH : IsIso (homologyComparison H I n) :=
    affineEtaleEvaluation_homologyComparison X V hV I hI hqc n
  have hGL : IsIso (homologyComparison (G ⋙ L) I n) := by
    rw [homologyComparison_comp]
    have := isIso_homologyComparison_of_exact L ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) n
    infer_instance
  have hcomp := homologyComparison_naturality_natTrans (G ⋙ L) α I n
  have : IsIso (HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I) n ≫
        homologyComparison H I n) := by
    rw [← hcomp]
    have := hα n
    infer_instance
  exact IsIso.of_isIso_comp_right _ (homologyComparison H I n)

end HodgeAtoms.Stack
