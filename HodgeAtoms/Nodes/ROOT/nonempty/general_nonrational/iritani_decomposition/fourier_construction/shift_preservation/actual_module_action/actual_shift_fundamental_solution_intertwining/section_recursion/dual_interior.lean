module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_conjugate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_fixed_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.dual_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_equivariance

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
import HodgeAtoms.Nodes.«def».iritani.master_borel_mixed_blowup.line_points
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
public import StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Immersion
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.infinityChart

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
open AlgebraicGeometry.ComplexProjectiveSpace
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "pt[" v "]" => vectorToComplexPoint (n := 1) (v).val (v).property
open CategoryTheory.Limits
theorem seidelDualInterior {k : ℤ} {Y F : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over,
      Point.map π z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (s : F.over ⟶ Y.over) (hs : ∀ x : ComplexPoint F.over, ∀ t : ℂˣ, t • (x ≫ s) = x ≫ s)
    (i₀ i₁ : F.over ⟶ E.variety.over)
    (h₀ : ∀ x : ComplexPoint F.over, Point.map i₀ x = E.points (seidelMk k seidelZeroVector (x ≫ s)))
    (h₁ : ∀ x : ComplexPoint F.over, Point.map i₁ x = E.points (seidelMk k seidelInfinityVector (x ≫ s)))
    (p : ComplexPoint Y.over) (hp : ∀ t : ℂˣ, t • p = p)
    (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c pt[v] = E.points (seidelMk k v p))
    [IsClosedImmersion s.left] (t : ℂˣ) (a : Y.over ⟶ Y.over)
    (ha : ∀ y : ComplexPoint Y.over, Point.map a y = t • y)
    (ca : s.left ≫ a.left = 𝟙 _ ≫ s.left) (cb : s.left ≫ 𝟙 _ = 𝟙 _ ≫ s.left)
    (hd : Epi (conormalSquareMap ca - conormalSquareMap cb))
    (f : SeidelVector → (Y.over ⟶ E.variety.over))
    (hf : ∀ v, ∀ y : ComplexPoint Y.over, Point.map (f v) y = E.points (seidelMk k v y))
    (x : ComplexPoint F.over) (hx : x ≫ s = p)
    {D : Scheme.{0}} (σ : D ⟶ S) (r : S ⟶ D) [Surjective r] (hrσ : r ≫ σ = 𝟙 _)
    (R : (P₁).left ⟶ pullback σ (P₁).hom)
    (hr : R ≫ pullback.fst σ (P₁).hom = (P₁).hom ≫ r)
    (hr' : R ≫ pullback.snd σ (P₁).hom = 𝟙 _)
    (z : SeidelVector → (D ⟶ pullback σ (P₁).hom))
    (hz : ∀ v, z v ≫ pullback.fst σ (P₁).hom = 𝟙 _)
    (hz' : ∀ v, z v ≫ pullback.snd σ (P₁).hom = σ ≫ pt[v].left)
    (m : pullback σ (P₁).hom ⟶ E.variety.scheme) (hm : m ≫ π.left = pullback.snd σ (P₁).hom)
    (hm' : R ≫ m = c.left) (l₀ l₁ : D ⟶ F.scheme)
    (he₀ : z seidelZeroVector ≫ m = l₀ ≫ i₀.left)
    (he₁ : z seidelInfinityVector ≫ m = l₁ ≫ i₁.left)
    (uniq : ∀ b : pullback σ (P₁).hom ⟶ E.variety.scheme, b ≫ π.left = pullback.snd σ (P₁).hom →
      R ≫ b = R ≫ m → z seidelZeroVector ≫ b = z seidelZeroVector ≫ m →
      z seidelInfinityVector ≫ b = z seidelInfinityVector ≫ m → b = m)
    (v : SeidelVector) :
    ∃ l : D ⟶ F.scheme, l ≫ F.structureMap = σ ∧ r ≫ l = x.left ∧
      z v ≫ m = l ≫ s.left ≫ (f v).left ∧
      ∀ u : ℂˣ, z (scaleSecondCoordinate u v) ≫ m =
        l ≫ s.left ≫ (f (scaleSecondCoordinate u v)).left := by
  have horbit (b u : ℂˣ) : ∃ A : E.variety.over ⟶ E.variety.over,
      (z v ≫ m) ≫ A.left = z (scaleSecondCoordinate u v) ≫ m ∧
      ∀ y : ComplexPoint Y.over, E.points (seidelMk k v y) ≫ A =
        E.points (seidelMk k (scaleSecondCoordinate u v) (b • y)) := by
    obtain ⟨A,B,hA,hB,hab,hi,hj,hcA,ha',hb'⟩ :=
      seidelDualOrbit E π hπ s hs i₀ i₁ h₀ h₁ p hp c hc b u
    refine ⟨A,?_,ha' v⟩
    apply seidelDualConjugate σ (P₁).hom π.left m hm r R hr hr' _ _ uniq A.left B.left hab (Over.w B)
    · rw [hm', ← Over.comp_left, hcA, Over.comp_left]
    · rw [he₀, Category.assoc, ← Over.comp_left, hi]
    · rw [he₁, Category.assoc, ← Over.comp_left, hj]
    · rw [hz,hz]
    · rw [hz',hz',Category.assoc,← Over.comp_left,hb']
  have sq := seidelFibreCartesian E v (f v) (hf v) π hπ
  haveI : IsClosedImmersion (f v).left := seidelFibreInclusion_isClosedImmersion E v _ (hf v)
  have hmv : (z v ≫ m) ≫ π.left = σ ≫ pt[v].left := by rw [Category.assoc,hm,hz']
  let y := sq.lift (z v ≫ m) σ hmv
  have hy : y ≫ (f v).left = z v ≫ m := sq.lift_fst _ _ _
  have hy' : y ≫ Y.structureMap = σ := sq.lift_snd _ _ _
  have hxy : r ≫ y = x.left ≫ s.left := by
    have hvr : r ≫ z v = pt[v].left ≫ R := by
      apply pullback.hom_ext
      · rw [Category.assoc,hz,Category.assoc,hr,← Category.assoc,Over.w,Category.comp_id]
        exact (Category.id_comp _).symm
      · rw [Category.assoc,hz',← Category.assoc,hrσ,Category.id_comp,Category.assoc,hr',Category.comp_id]
    have hpt : pt[v] ≫ c = (x ≫ s) ≫ f v := by
      rw [hx]
      exact (hc v).trans (hf v p).symm
    rw [← cancel_mono (f v).left, Category.assoc, hy, ← Category.assoc, hvr, Category.assoc, hm',
      ← Over.comp_left, hpt, Over.comp_left, Over.comp_left]
  have hfix : y ≫ a.left = y := by
    obtain ⟨A,hA,hfA⟩ := horbit t 1
    have h : scaleSecondCoordinate 1 v = v := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [scaleSecondCoordinate]
    rw [h] at hA hfA
    have hfa : a ≫ f v = f v ≫ A := by
      apply Stacks.Varieties.overHom_ext_of_points
      intro q
      change Point.map (f v) (Point.map a q) = Point.map (f v) q ≫ A
      rw [ha,hf,hf,hfA]
    rw [← cancel_mono (f v).left,Category.assoc,← Over.comp_left,hfa,Over.comp_left,
      ← Category.assoc,hy,hA]
  obtain ⟨l,hl⟩ := seidelDualFixedLift Y F s a ca cb hd r y hfix x.left hxy
  refine ⟨l,?_,?_,?_,?_⟩
  · rw [← hy',← hl, Category.assoc]
    exact congrArg (l ≫ ·) (Over.w s).symm
  · rw [← cancel_mono s.left, Category.assoc,hl,hxy]
  · rw [← Category.assoc,hl,hy]
  · intro u
    obtain ⟨A,hA,hfA⟩ := horbit 1 u
    have hfa : f v ≫ A = f (scaleSecondCoordinate u v) := by
      apply Stacks.Varieties.overHom_ext_of_points
      intro q
      change Point.map (f v) q ≫ A = Point.map (f _) q
      rw [hf,hfA,one_smul,hf]
    rw [← hA, ← hy, Category.assoc, ← Over.comp_left, hfa, ← Category.assoc, hl]
end HodgeAtoms
