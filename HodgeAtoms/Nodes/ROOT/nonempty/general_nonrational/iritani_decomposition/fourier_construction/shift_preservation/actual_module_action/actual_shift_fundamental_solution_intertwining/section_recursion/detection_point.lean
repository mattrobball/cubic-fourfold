module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tangent_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_tangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_stable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_family

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_model

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Pt₀" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

theorem seidelDetectionPoint (Y F : SmoothProjectiveComplexVariety)
    (s : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T₁) [ModObj (T₁).X Y.over]
    (i : Fin 2 → (F.over ⟶ Y.over))
    (ht : ∀ (x : ComplexPoint F.over)
      (u : letI := degreeStableMapProperty_isClosed Y 2 s
        (degreeStableMapProperty Y 2 s).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩),
      (∀ m, (degreeEvaluationOver Y 2 s (Over.mk (𝟙 S)) m u).left =
        (Point.map (i m) x).left) →
      ∀ Tan : FiniteLocallyFreeSheaf Y.scheme,
      Nonempty (Tan.dual.obj ≅ Stacks.Smooth.cotangentSheaf Y.structureMap) →
      Subsingleton (Scheme.Modules.Cohomology ((Scheme.Modules.pullback
        (u.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S))).obj Tan.obj) 1)) :
    let Ms := stableMapEquivariantChowStack Y T₁ hT 2 s (𝟙 T₁)
    let M := Ms.toStackOver
    let hM := Ms.isDM.1
    let hS := schemeStack_isDeligneMumford S
    let f := fun m => (stableMapMarkedEvaluationOver Y T₁ hT 2 s (𝟙 T₁) m).left
    ∀ (Ob : RelativePerfectObstructionTheory M.toBase hM hS.isAlgebraicStack),
      IsStableMapAbsoluteObstructionArrow Y 2 s (M := M) hM hS.isAlgebraicStack Ob →
    ∀ (G : StackOver S) 
      (w : StackOver.Hom ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ G)
      (inc : StackOver.Hom G M)
      (hi : ∀ m, w.left.vcomp (inc.left.vcomp (f m)) = schemeStackMap (i m).left),
    ∀ x : ComplexPoint F.over, Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback ((schemeStackMap (show S ⟶ F.scheme from x.left)).vcomp
        (w.left.vcomp inc.left)) hM hS).obj (DerivedCategory.Q.obj Ob.resolution))) := by
  intro Ms M hM hS f Ob hOb G w inc hi x
  let a : StackOver.Hom Pt₀ ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ :=
    StackOver.Hom.mk' (schemeStackMap x.left) (fun U z => by
      simp only [HodgeAtoms.schemeStackMap_def]
      exact (congrArg (fun t => z.down.as ≫ t) (show x.left ≫ F.structureMap = 𝟙 S from
        Over.w x)).trans (Category.comp_id _))
  let p : StackOver.Hom Pt₀ M :=
    show StackOver.toOver Pt₀ ⟶ StackOver.toOver M from
      (show StackOver.toOver Pt₀ ⟶
          StackOver.toOver ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ from a) ≫
        (show StackOver.toOver ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ ⟶
            StackOver.toOver G from w) ≫
          (show StackOver.toOver G ⟶ StackOver.toOver M from inc)
  refine stableMap_point_negOne_isZero Y 2 s hM hS.isAlgebraicStack Ob hOb p ?_
  rintro u ⟨hu⟩
  have hev (m : Fin 2) : (degreeEvaluationOver Y 2 s (Over.mk (𝟙 S)) m u).left =
      (Point.map (i m) x).left := by
    rw [← stableMapMarkedEvaluationOver_of_iso Y T₁ hT 2 s (𝟙 T₁) m (Over.mk (𝟙 S))
      ((p.left.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) u hu]
    change (((w.left.vcomp (inc.left.vcomp (f m))).app ⟨op S⟩).toFunctor.obj
      (((schemeStackMap x.left).app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)).down.as = _
    rw [hi, schemeStackMap_def, schemeStackMap_def]
    change (𝟙 S ≫ x.left) ≫ (i m).left = x.left ≫ (i m).left
    rw [Category.id_comp]
  exact ht x u hev
end HodgeAtoms
