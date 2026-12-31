module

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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.Algebra.DualNumber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.exceptional_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_ends_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.fibre_inclusion_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.orbit_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion_dual_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Immersion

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
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "evAt[" Y ", " f ", " j "]" =>
  (f).toStableMap.obj.of.obj.ev (j) ≫ Limits.pullback.fst (Y).structureMap (𝟙 Pt)
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)
attribute [local instance high] SubMulAction.mulAction


/-- Acting by a point on a restricted action is acting by the image point. -/
theorem seidelEndMotion_scalarRestriction_smul {G H Y : Over S} [MonObj G] [MonObj H]
    [ModObj H Y] (φ : G ⟶ H) [IsMonHom φ] (t : 𝟙_ (Over S) ⟶ G) :
    letI : ModObj G Y := Mod.scalarRestriction φ Y
    ((SemiCartesianMonoidalCategory.toUnit Y ≫ t) • (𝟙 Y)).left =
      ((SemiCartesianMonoidalCategory.toUnit Y ≫ (t ≫ φ)) • (𝟙 Y)).left := by
  letI : ModObj G Y := Mod.scalarRestriction φ Y
  show ((SemiCartesianMonoidalCategory.toUnit Y ≫ t) • (𝟙 Y)).left =
    ((SemiCartesianMonoidalCategory.toUnit Y ≫ (t ≫ φ)) • (𝟙 Y)).left
  apply congrArg Over.Hom.left
  rw [CategoryTheory.Hom.smul_def, CategoryTheory.Hom.smul_def, Mod.scalarRestriction_smul,
    ← Category.assoc]
  have hlift : CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit Y ≫ t) (𝟙 Y) ≫
        MonoidalLeftActionStruct.actionHomLeft φ Y =
      CartesianMonoidalCategory.lift (SemiCartesianMonoidalCategory.toUnit Y ≫ (t ≫ φ)) (𝟙 Y) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonoidalLeftActionStruct.actionHomLeft]
  rw [hlift]

/-- An equivariant morphism from a trivially acted-on source is fixed by every point action. -/
theorem seidelEndMotion_fixed_of_modHom {G : Grp (Over S)} {Y F : Over S} [ModObj G.X Y]
    (i : F ⟶ Y) :
    letI : ModObj G.X F := ModObj.trivialAction _ _
    [IsModHom G.X i] → ∀ t : 𝟙_ (Over S) ⟶ G.X,
      i.left ≫ ((SemiCartesianMonoidalCategory.toUnit Y ≫ t) • (𝟙 Y)).left =
        𝟙 _ ≫ i.left := by
  letI : ModObj G.X F := ModObj.trivialAction _ _
  intro _ t
  let mY : Y ⟶ G.X := SemiCartesianMonoidalCategory.toUnit Y ≫ t
  let mF : F ⟶ G.X := SemiCartesianMonoidalCategory.toUnit F ≫ t
  have hμ : i ≫ mY = mF := by
    show i ≫ (SemiCartesianMonoidalCategory.toUnit Y ≫ t) =
      SemiCartesianMonoidalCategory.toUnit F ≫ t
    rw [← Category.assoc]
    congr 1
    ext
    simp [Over.toUnit_left, i.w]
  have hlift : i ≫ CartesianMonoidalCategory.lift mY (𝟙 Y) =
      CartesianMonoidalCategory.lift mF i := by
    rw [← CartesianMonoidalCategory.lift_comp_fst_snd
      (i ≫ CartesianMonoidalCategory.lift mY (𝟙 Y))]
    congr 1
    · simp [CartesianMonoidalCategory.lift_fst, hμ]
    · simp [CartesianMonoidalCategory.lift_snd]
  have htriv : mF • (𝟙 F) = 𝟙 F := by
    rw [CategoryTheory.Hom.smul_def]
    have hsmF : ModObj.smul (M := G.X) (X := F) = snd G.X F := rfl
    rw [hsmF]
    simp
  have hOver : i ≫ (mY • (𝟙 Y)) = 𝟙 F ≫ i := by
    calc i ≫ (mY • (𝟙 Y))
        = CartesianMonoidalCategory.lift mF i ≫ (ModObj.smul (M := G.X) (X := Y)) := by
          rw [CategoryTheory.Hom.smul_def, ← Category.assoc, hlift]
      _ = mF • i := (CategoryTheory.Hom.smul_def F mF i).symm
      _ = mF • (𝟙 F ≫ i) := by rw [Category.id_comp]
      _ = (mF • (𝟙 F)) ≫ i := (IsModHom.map_smul ..).symm
      _ = 𝟙 F ≫ i := by rw [htriv]
  exact congrArg Over.Hom.left hOver

open scoped MonoidalLeftAction in
/-- The master fixed component inclusion is equivariant for the trivial action on its source. -/
theorem seidelEndMotion_isModHom_master (j : Fin 3) (F : SmoothProjectiveComplexVariety)
    (e : F.over ≅ Fc[g, j].1) :
    @IsModHom (Over S) _ _ (Over S) _ _ (T).X _ F.over (masterBlowup X.over I)
      (ModObj.trivialAction _ _) g.action (e.hom ≫ Fc[g, j].2) := by
  letI : ModObj (T).X F.over := ModObj.trivialAction _ _
  letI : ModObj (T).X (masterBlowup X.over I) := g.action
  have hF : (![MasterFixedComponent.X, .Z, .Xt] j) ≠ .whole := by fin_cases j <;> simp
  refine ⟨?_⟩
  have hfix := (seidelMasterComponent_properties g _ hF).2 ((T).X ⊙ₗ F.over)
    (γ[F.over] ≫ e.hom) (CartesianMonoidalCategory.fst _ _)
  have h1 : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _) γ[F.over] ≫
        ((T).X ⊴ₗ (e.hom ≫ Fc[g, j].2)) =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _)
        (γ[F.over] ≫ (e.hom ≫ Fc[g, j].2)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hlift : CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.fst ((T).X) F.over) γ[(T).X, F.over] = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
    rfl
  have hR : ((T).X ⊴ₗ (e.hom ≫ Fc[g, j].2)) ≫ γ[masterBlowup X.over I] =
      CartesianMonoidalCategory.fst ((T).X) F.over •
        (γ[F.over] ≫ (e.hom ≫ Fc[g, j].2)) := by
    calc ((T).X ⊴ₗ (e.hom ≫ Fc[g, j].2)) ≫ γ[masterBlowup X.over I]
        = (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst _ _) γ[F.over] ≫
            ((T).X ⊴ₗ (e.hom ≫ Fc[g, j].2))) ≫ γ[masterBlowup X.over I] := by
          rw [hlift, Category.id_comp]
      _ = CartesianMonoidalCategory.fst ((T).X) F.over •
            (γ[F.over] ≫ (e.hom ≫ Fc[g, j].2)) := by
          rw [← Category.assoc, h1]
          exact (CategoryTheory.Hom.smul_def ..).symm
  rw [hR, ← Category.assoc]
  exact hfix.symm

end HodgeAtoms
