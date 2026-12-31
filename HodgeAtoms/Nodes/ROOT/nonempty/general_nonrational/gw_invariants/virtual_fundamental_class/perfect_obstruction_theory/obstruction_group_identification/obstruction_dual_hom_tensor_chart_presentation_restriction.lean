module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
public import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.BaseChangeNilpotentSmooth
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
/-- The adjoint of restriction on quasi-coherent sections is invertible
between affine objects of the small étale site. -/
theorem affineEtaleRestriction_adjoint_isIso
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ U)
    (hU : IsAffineEtaleObject U) (hV : IsAffineEtaleObject V)
    [IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op U))]
    [IsMulCommutative ((structureSheaf X.toSchPseudofunctor).obj.obj (op V))]
    (M : SheafOfModules.{u+1} (structureSheaf X.toSchPseudofunctor))
    (hM : M.IsQuasicoherent) :
    let O := structureSheaf X.toSchPseudofunctor
    let φ := (O.obj.map f.op).hom
    let adj := ModuleCat.extendRestrictScalarsAdj.{u+1,u+1,u+1}
      (R := O.obj.obj (op U)) (S := O.obj.obj (op V)) φ
    IsIso ((adj.homEquiv (M.val.obj (op U)) (M.val.obj (op V))).symm (M.val.map f.op)) := by
  intro O φ adj
  let R : Type (u+1) := O.obj.obj (op U)
  let S : Type (u+1) := O.obj.obj (op V)
  let T : Over U := Over.mk (𝟙 U)
  let Z : Over U := Over.mk f
  let a : Z ⟶ T := Over.homMk f (Category.comp_id f)
  obtain ⟨p⟩ := affineSlice_qcoh_presentation X hX U hU (M.over U)
    (sliceRestriction_isQuasicoherent M hM U)
  have := Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (O.over U) T
  have hp : Nonempty ((M.over U).over T).Presentation :=
    ⟨p.map (SheafOfModules.overFunctor (O.over U) T)
      (Stacks.SheafOfModules.overFunctorUnitIso (O.over U) T)⟩
  have ht : IsMulCommutative ((O.over U).obj.obj (op T)) := inferInstanceAs (IsMulCommutative R)
  have hz : IsMulCommutative ((O.over U).obj.obj (op Z)) := inferInstanceAs (IsMulCommutative S)
  refine Stacks.ModuleCat.isIso_homEquiv_symm_of_isBaseChange.{u+1,u+1} (R := R) (S := S)
    φ (X := M.val.obj (op U)) (Y := M.val.obj (op V)) (M.val.map f.op) ?_
  letI : Algebra R S := φ.toAlgebra
  letI : Module R (M.val.obj (op V)) := Module.compHom _ φ
  have hTower : IsScalarTower R S (M.val.obj (op V)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact @affineSlice_presentedSections_isBaseChange X.toSchPseudofunctor U T Z a hU hV (M.over U) hp ht hz hTower

end HodgeAtoms.Stack
