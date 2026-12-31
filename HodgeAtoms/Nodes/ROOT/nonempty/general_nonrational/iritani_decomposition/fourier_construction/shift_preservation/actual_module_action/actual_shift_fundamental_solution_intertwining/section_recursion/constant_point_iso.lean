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
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.Algebra.DualNumber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fixed_point.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_point_iso.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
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
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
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

/-- A stable map in the class of the constant sections with both ends on the fixed component is
determined by its first end, and has no automorphisms. -/
@[blueprint "HodgeAtoms.seidelConstantSection_point_iso"]
theorem seidelConstantSection_point_iso (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (e : F.over ≅ Fc[g, j].1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    ∀ (i₀ i₁ : F.over ⟶ E.variety.over),
      (∀ x : ComplexPoint F.over, Point.map i₀ x =
        E.points (seidelFibreZero k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
      (∀ x : ComplexPoint F.over, Point.map i₁ x =
        E.points (seidelFibreInfinity k F[X, I] (x ≫ e.hom ≫ Fc[g, j].2))) →
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec →
    ∀ s ∈ representedStableMapHomologyClasses E.variety.over ε,
    ∀ (hT : IsSplitTorusOver T₁) (act : ModObj (T₁).X E.variety.over),
    letI := act
    let Ms := stableMapEquivariantChowStack E.variety T₁ hT 2 s (𝟙 T₁)
    let ev := fun m : Fin 2 => (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) m).left
    ∀ v v' : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩,
      ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj v).down.as = 𝟙 S →
      (∃ l : S ⟶ F.scheme, l ≫ i₀.left = (((ev 0).app ⟨op S⟩).toFunctor.obj v).down.as) →
      (∃ l : S ⟶ F.scheme, l ≫ i₁.left = (((ev 1).app ⟨op S⟩).toFunctor.obj v).down.as) →
      (∃ l : S ⟶ F.scheme, l ≫ i₁.left = (((ev 1).app ⟨op S⟩).toFunctor.obj v').down.as) →
      (((ev 0).app ⟨op S⟩).toFunctor.obj v).down.as =
        (((ev 0).app ⟨op S⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v') ∧ Subsingleton (v ⟶ v') := by
  intro E sec i₀ i₁ hi₀ hi₁ ε hε s hs hT act Ms ev v v' hb h0 h1 h1' hEq
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : ModObj (T₁).X E.variety.over := act
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  have hmem : ∀ (w : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩)
      (hw : ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj w).down.as = 𝟙 S) (j : Fin 2),
      ((((ev j).app ⟨op S⟩).toFunctor.obj w).down.as : S ⟶ E.variety.scheme) ≫
        E.variety.over.hom = 𝟙 S := by
    intro w hw j
    have h := stackOverHom_value_base (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) j)
      S w _ rfl
    rwa [hw] at h
  have hb' : ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj v').down.as = 𝟙 S := by
    have e1 := stackOverHom_value_base (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) 0)
      S v' _ rfl
    have e2 := stackOverHom_value_base (stableMapMarkedEvaluationOver E.variety T₁ hT 2 s (𝟙 T₁) 0)
      S v _ rfl
    rw [← e1, ← hEq, e2, hb]
  letI := degreeStableMapProperty_isClosed E.variety 2 s
  have realize : ∀ w : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩,
      ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj w).down.as = 𝟙 S →
      ∃ (q : (degreeStableMapProperty E.variety 2 s).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩)
        (f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀),
        f.toStableMap.obj.of.obj = q.obj.of.obj ∧
        (∀ j, evAt[E.variety, f, j] = (((ev j).app ⟨op S⟩).toFunctor.obj w).down.as) ∧
        Nonempty (((inclFibre (F := Ms.stack.val) S (𝟙 S)).obj q) ≅ w) :=
    fun w hw => stableMapPoint_realize E.variety T₁ hT 2 s (𝟙 T₁) w hw
  obtain ⟨q, f, hfobj, hfev, hfw⟩ := realize v hb
  obtain ⟨q', f', hf'obj, hf'ev, hfw'⟩ := realize v' hb'
  obtain ⟨l0, hl0⟩ := h0
  obtain ⟨l1, hl1⟩ := h1
  obtain ⟨l1', hl1'⟩ := h1'
  have hl0mem : l0 ≫ F.over.hom = 𝟙 S := by
    have h := congrArg (· ≫ E.variety.over.hom) hl0
    rwa [Category.assoc, Over.w i₀, hmem v hb 0] at h
  have hl1mem : l1 ≫ F.over.hom = 𝟙 S := by
    have h := congrArg (· ≫ E.variety.over.hom) hl1
    rwa [Category.assoc, Over.w i₁, hmem v hb 1] at h
  have hl1'mem : l1' ≫ F.over.hom = 𝟙 S := by
    have h := congrArg (· ≫ E.variety.over.hom) hl1'
    rwa [Category.assoc, Over.w i₁, hmem v' hb' 1] at h
  have hends : ∃ x y : ComplexPoint Fc[g, j].1,
      evAt[E.variety, f, 0] =
        (E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))).left ∧
      evAt[E.variety, f, 1] =
        (E.points (seidelFibreInfinity k F[X, I] (y ≫ Fc[g, j].2))).left := by
    let ptF0 : pt₀ ⟶ F.over := Over.homMk l0 hl0mem
    let ptF1 : pt₀ ⟶ F.over := Over.homMk l1 hl1mem
    refine ⟨ptF0 ≫ e.hom, ptF1 ≫ e.hom, ?_, ?_⟩
    · rw [hfev 0, ← hl0, Category.assoc]
      exact congrArg Over.Hom.left (hi₀ ptF0)
    · rw [hfev 1, ← hl1, Category.assoc]
      exact congrArg Over.Hom.left (hi₁ ptF1)
  have hends' : ∃ x y : ComplexPoint Fc[g, j].1,
      evAt[E.variety, f', 0] =
        (E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))).left ∧
      evAt[E.variety, f', 1] =
        (E.points (seidelFibreInfinity k F[X, I] (y ≫ Fc[g, j].2))).left := by
    let ptF0 : pt₀ ⟶ F.over := Over.homMk l0 hl0mem
    let ptF1' : pt₀ ⟶ F.over := Over.homMk l1' hl1'mem
    refine ⟨ptF0 ≫ e.hom, ptF1' ≫ e.hom, ?_, ?_⟩
    · rw [hf'ev 0, ← hEq, ← hl0, Category.assoc]
      exact congrArg Over.Hom.left (hi₀ ptF0)
    · rw [hf'ev 1, ← hl1', Category.assoc]
      exact congrArg Over.Hom.left (hi₁ ptF1')
  obtain ⟨p, c, ec, hcp, hceq, hev0, hev1⟩ :=
    seidelConstantSection_rigid X I r hr hcodim g k hk j ε hε s hs f hends
  obtain ⟨p', c', ec', hcp', hceq', hev0', hev1'⟩ :=
    seidelConstantSection_rigid X I r hr hcodim g k hk j ε hε s hs f' hends'
  have hpp : p = p' := by
    have h1 : (E.points (seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2))).left =
        (E.points (seidelFibreZero k F[X, I] (p' ≫ Fc[g, j].2))).left := by
      rw [← hev0, hfev 0, hEq, ← hf'ev 0, hev0']
    have h2 : seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2) =
        seidelFibreZero k F[X, I] (p' ≫ Fc[g, j].2) := by
      have h1' : E.points (seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2)) =
          E.points (seidelFibreZero k F[X, I] (p' ≫ Fc[g, j].2)) :=
        Over.OverMorphism.ext h1
      have h2' := congrArg E.points.symm h1'
      simpa using h2'
    have h3 : (p ≫ Fc[g, j].2) = (p' ≫ Fc[g, j].2) := seidelFibreZero_injective k F[X, I] h2
    have hcl : IsClosedImmersion Fc[g, j].2.left := (seidelMasterComponent_properties g _ (by fin_cases j <;> simp)).1
    haveI : LocallyOfFiniteType (e.hom.left ≫ Fc[g, j].1.hom) := by
      rw [Over.w e.hom]; infer_instance
    haveI : LocallyOfFiniteType Fc[g, j].1.hom := by
      have h1 : LocallyOfFiniteType (e.inv.left ≫ (e.hom.left ≫ Fc[g, j].1.hom)) :=
        inferInstanceAs (LocallyOfFiniteType (e.inv.left ≫ (e.hom.left ≫ Fc[g, j].1.hom)))
      have hid : e.inv.left ≫ e.hom.left = 𝟙 Fc[g, j].1.left :=
        congrArg Over.Hom.left e.inv_hom_id
      have h2 : e.inv.left ≫ (e.hom.left ≫ Fc[g, j].1.hom) = Fc[g, j].1.hom := by
        rw [← Category.assoc, hid]
        simp
      rwa [h2] at h1
    apply complexPoint_eq_of_underlying_eq
    have h4 := congrArg Point.underlying h3
    change (Point.map Fc[g, j].2 p).underlying = (Point.map Fc[g, j].2 p').underlying at h4
    rw [AlgebraicGeometry.Point.underlying_map, AlgebraicGeometry.Point.underlying_map] at h4
    exact hcl.isClosedEmbedding.injective h4
  subst hpp
  have hExt : ∀ {Y : Over S} [IsSeparated Y.hom] (a b : P₁ ⟶ Y),
      (∀ v : SeidelVector, Point.map a (vectorToComplexPoint (n := 1) v.val v.property) =
        Point.map b (vectorToComplexPoint (n := 1) v.val v.property)) → a = b := by
    intro Y hYsep a b hab
    haveI : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
    haveI : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth (n := 1) (f := (P₁).hom)
    haveI : IsReduced (P₁).left := AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth (P₁).hom
    haveI : JacobsonSpace (P₁).left := LocallyOfFiniteType.jacobsonSpace (P₁).hom
    have hsub : closedPoints (P₁).left ⊆ Set.range (Limits.equalizer.ι a b).left := by
      intro y hy
      let z : ComplexPoint P₁ :=
        Over.homMk (pointOfClosedPoint (P₁).hom y (hy : IsClosed {y}))
          (pointOfClosedPoint_comp (P₁).hom y (hy : IsClosed {y}))
      obtain ⟨⟨v, hv⟩, hz⟩ := surjective_vectorToComplexPoint z
      have hmap : Point.map a z = Point.map b z := by
        rw [← hz]
        exact hab ⟨v, hv⟩
      have hcond : z ≫ a = z ≫ b :=
        Over.OverMorphism.ext (congrArg Over.Hom.left hmap)
      refine ⟨(Limits.equalizer.lift z hcond).left (IsLocalRing.closedPoint ℂ), ?_⟩
      have h1 : (((Limits.equalizer.lift z hcond) ≫ Limits.equalizer.ι a b)).left
          (IsLocalRing.closedPoint ℂ) = y := by
        rw [Limits.equalizer.lift_ι]
        exact pointOfClosedPoint_apply (P₁).hom y (hy : IsClosed {y}) _
      exact h1
    have hrange : Set.range (Limits.equalizer.ι a b).left = Set.univ := by
      have hclosed : IsClosed (Set.range (Limits.equalizer.ι a b).left) :=
        (AlgebraicGeometry.isClosedImmersion_equalizer_ι_left a b).isClosedEmbedding.isClosedMap.isClosed_range
      exact Set.eq_univ_of_forall fun x =>
        hclosed.closure_subset_iff.mpr hsub (by rw [closure_closedPoints]; trivial)
    haveI : Surjective (Limits.equalizer.ι a b).left :=
      ⟨fun x => by
        have hx : x ∈ Set.range (Limits.equalizer.ι a b).left := by
          rw [hrange]
          exact Set.mem_univ x
        obtain ⟨w, hw⟩ := hx
        exact ⟨w, hw⟩⟩
    haveI : IsIso (Limits.equalizer.ι a b).left :=
      AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective _
    haveI : IsIso (Limits.equalizer.ι a b) :=
      ⟨(Over.isoMk (asIso (Limits.equalizer.ι a b).left)
        (Over.w (Limits.equalizer.ι a b))).inv,
       (Over.isoMk (asIso (Limits.equalizer.ι a b).left)
        (Over.w (Limits.equalizer.ι a b))).hom_inv_id,
       (Over.isoMk (asIso (Limits.equalizer.ι a b).left)
        (Over.w (Limits.equalizer.ι a b))).inv_hom_id⟩
    exact (cancel_epi (Limits.equalizer.ι a b)).mp (Limits.equalizer.condition a b)
  haveI : IsProper (P₁).hom := ProjectiveSpace.toBaseProper (Fin 2) S
  have hExtP1 : ∀ a b : P₁ ⟶ P₁, (∀ v : SeidelVector,
      Point.map a (vectorToComplexPoint (n := 1) v.val v.property) =
      Point.map b (vectorToComplexPoint (n := 1) v.val v.property)) → a = b :=
    fun a b hab => hExt a b hab
  have hExtE : ∀ a b : P₁ ⟶ E.variety.over, (∀ v : SeidelVector,
      Point.map a (vectorToComplexPoint (n := 1) v.val v.property) =
      Point.map b (vectorToComplexPoint (n := 1) v.val v.property)) → a = b :=
    fun a b hab => hExt a b hab
  have hcc : c = c' := hExtE c c' (fun v => by rw [hcp v, hcp' v])
  obtain ⟨π, hπ⟩ := seidelAlgebraicProjection E
  have hπc : c ≫ π = 𝟙 P₁ := by
    apply hExtP1
    intro v
    rw [Point.map_comp_apply, hcp v, hπ, E.points.symm_apply_apply, seidelProjection_mk,
      AlgebraicGeometry.Point.map_id]
    rfl
  have hmark : ∀ i, (f.toStableMap.obj.of.obj).curve.marking i ≫ ec.inv.left =
      (f'.toStableMap.obj.of.obj).curve.marking i ≫ ec'.inv.left := by
    intro i
    have key : ∀ (g : Stack.GenusZeroStableMap E.variety.over 2 s pt₀)
        (cc : P₁ ⟶ E.variety.over) (ee : P₁ ≅ Over.mk g.toStableMap.obj.of.obj.curve.toBase),
        cc.left = ee.hom.left ≫ g.toStableMap.obj.of.obj.map ≫
          Limits.pullback.fst E.variety.structureMap (𝟙 Pt) →
        (hπcc : cc ≫ π = 𝟙 P₁) →
        (g.toStableMap.obj.of.obj).curve.marking i ≫ ee.inv.left ≫ cc.left ≫ π.left =
        (g.toStableMap.obj.of.obj).curve.marking i ≫ ee.inv.left := by
      intro g cc ee hcc2 hπcc
      have h1 : ee.inv.left ≫ cc.left =
          g.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst E.variety.structureMap (𝟙 Pt) := by
        have hid : ee.inv.left ≫ ee.hom.left =
            𝟙 (Over.mk g.toStableMap.obj.of.obj.curve.toBase).left :=
          congrArg Over.Hom.left ee.inv_hom_id
        rw [hcc2, ← Category.assoc, hid]
        simp
      have h2 : (cc ≫ π).left = 𝟙 (P₁).left := congrArg Over.Hom.left hπcc
      calc (g.toStableMap.obj.of.obj).curve.marking i ≫ ee.inv.left ≫ cc.left ≫ π.left
          = (g.toStableMap.obj.of.obj).curve.marking i ≫ ee.inv.left ≫ (cc ≫ π).left := by
            simp [Category.assoc]
        _ = (g.toStableMap.obj.of.obj).curve.marking i ≫ ee.inv.left := by
            rw [h2, Category.comp_id]
    have eva : ∀ (g : Stack.GenusZeroStableMap E.variety.over 2 s pt₀)
        (cc : P₁ ⟶ E.variety.over) (ee : P₁ ≅ Over.mk g.toStableMap.obj.of.obj.curve.toBase),
        cc.left = ee.hom.left ≫ g.toStableMap.obj.of.obj.map ≫
          Limits.pullback.fst E.variety.structureMap (𝟙 Pt) →
        (g.toStableMap.obj.of.obj).curve.marking i ≫ ee.inv.left ≫ cc.left =
        evAt[E.variety, g, i] := by
      intro g cc ee hcc2
      have h1 : ee.inv.left ≫ cc.left =
          g.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst E.variety.structureMap (𝟙 Pt) := by
        have hid : ee.inv.left ≫ ee.hom.left =
            𝟙 (Over.mk g.toStableMap.obj.of.obj.curve.toBase).left :=
          congrArg Over.Hom.left ee.inv_hom_id
        rw [hcc2, ← Category.assoc, hid]
        simp
      rw [h1, ← Category.assoc, PrestableMap.marking_comp_map]
    have hEv : evAt[E.variety, f, i] = evAt[E.variety, f', i] := by
      fin_cases i
      · exact (hfev 0).trans (hEq.trans (hf'ev 0).symm)
      · exact hev1.trans hev1'.symm
    calc (f.toStableMap.obj.of.obj).curve.marking i ≫ ec.inv.left
        = (f.toStableMap.obj.of.obj).curve.marking i ≫ ec.inv.left ≫ c.left ≫ π.left :=
          (key f c ec hceq hπc).symm
      _ = evAt[E.variety, f, i] ≫ π.left := by
          have h := eva f c ec hceq
          calc (f.toStableMap.obj.of.obj).curve.marking i ≫ ec.inv.left ≫ c.left ≫ π.left
              = ((f.toStableMap.obj.of.obj).curve.marking i ≫ ec.inv.left ≫ c.left) ≫ π.left := by
                simp [Category.assoc]
            _ = evAt[E.variety, f, i] ≫ π.left := by rw [h]
      _ = evAt[E.variety, f', i] ≫ π.left := by rw [hEv]
      _ = (f'.toStableMap.obj.of.obj).curve.marking i ≫ ec'.inv.left := by
          have h1 := eva f' c' ec' hceq'
          have h2 := key f' c' ec' hceq' (by rw [← hcc]; exact hπc)
          calc evAt[E.variety, f', i] ≫ π.left
              = ((f'.toStableMap.obj.of.obj).curve.marking i ≫ ec'.inv.left ≫ c'.left) ≫ π.left := by
                rw [h1]
            _ = (f'.toStableMap.obj.of.obj).curve.marking i ≫ ec'.inv.left := by
                simp only [Category.assoc]
                exact h2
  let eTot : (f.toStableMap.obj.of.obj).curve.total ≅ (f'.toStableMap.obj.of.obj).curve.total :=
    ⟨ec.inv.left ≫ ec'.hom.left, ec'.inv.left ≫ ec.hom.left, by
      have h1 : ec.inv.left ≫ ec.hom.left =
          𝟙 (Over.mk (f.toStableMap.obj.of.obj).curve.toBase).left :=
        congrArg Over.Hom.left ec.inv_hom_id
      have h2 : ec'.inv.left ≫ ec'.hom.left =
          𝟙 (Over.mk (f'.toStableMap.obj.of.obj).curve.toBase).left :=
        congrArg Over.Hom.left ec'.inv_hom_id
      have h2' : ec'.hom.left ≫ ec'.inv.left = 𝟙 (P₁).left :=
        congrArg Over.Hom.left ec'.hom_inv_id
      calc (ec.inv.left ≫ ec'.hom.left) ≫ (ec'.inv.left ≫ ec.hom.left)
          = ec.inv.left ≫ ((ec'.hom.left ≫ ec'.inv.left) ≫ ec.hom.left) := by
            simp [Category.assoc]
        _ = ec.inv.left ≫ ec.hom.left := by rw [h2']; simp
        _ = 𝟙 (f.toStableMap.obj.of.obj).curve.total := h1, by
      have h1 : ec.hom.left ≫ ec.inv.left = 𝟙 (P₁).left :=
        congrArg Over.Hom.left ec.hom_inv_id
      have h2 : ec'.inv.left ≫ ec'.hom.left =
          𝟙 (Over.mk (f'.toStableMap.obj.of.obj).curve.toBase).left :=
        congrArg Over.Hom.left ec'.inv_hom_id
      calc (ec'.inv.left ≫ ec.hom.left) ≫ (ec.inv.left ≫ ec'.hom.left)
          = ec'.inv.left ≫ ((ec.hom.left ≫ ec.inv.left) ≫ ec'.hom.left) := by
            simp [Category.assoc]
        _ = ec'.inv.left ≫ ec'.hom.left := by rw [h1]; simp
        _ = 𝟙 (f'.toStableMap.obj.of.obj).curve.total := h2⟩
  have heTot : eTot.hom ≫ (f'.toStableMap.obj.of.obj).curve.toBase =
      (f.toStableMap.obj.of.obj).curve.toBase := by
    have hw1 : ec'.hom.left ≫ (f'.toStableMap.obj.of.obj).curve.toBase = (P₁).hom :=
      Over.w ec'.hom
    have hw2 : ec.inv.left ≫ (P₁).hom = (f.toStableMap.obj.of.obj).curve.toBase :=
      Over.w ec.inv
    show (ec.inv.left ≫ ec'.hom.left) ≫ (f'.toStableMap.obj.of.obj).curve.toBase = _
    rw [Category.assoc, hw1, hw2]
  have hmTot : ∀ i, (f.toStableMap.obj.of.obj).curve.marking i ≫ eTot.hom =
      (f'.toStableMap.obj.of.obj).curve.marking i := by
    intro i
    have h := hmark i
    calc (f.toStableMap.obj.of.obj).curve.marking i ≫ eTot.hom
        = ((f.toStableMap.obj.of.obj).curve.marking i ≫ ec.inv.left) ≫ ec'.hom.left := by
          simp [eTot, Category.assoc]
      _ = (f'.toStableMap.obj.of.obj).curve.marking i := by
          have hid : ec'.inv.left ≫ ec'.hom.left =
              𝟙 (Over.mk (f'.toStableMap.obj.of.obj).curve.toBase).left :=
            congrArg Over.Hom.left ec'.inv_hom_id
          rw [h, Category.assoc, hid]
          simp
  let ePt : (f.toStableMap.obj.of.obj).curve ≅ (f'.toStableMap.obj.of.obj).curve :=
    PointedPrestableFamily.isoMk eTot heTot hmTot
  have hmapcomp : ePt.hom.hom ≫ (f'.toStableMap.obj.of.obj).map =
      (f.toStableMap.obj.of.obj).map := by
    rw [PointedPrestableFamily.isoMk_hom_hom]
    apply Limits.pullback.hom_ext
    · have e1 : (f'.toStableMap.obj.of.obj).map ≫
          Limits.pullback.fst E.variety.structureMap (𝟙 Pt) = ec'.inv.left ≫ c'.left := by
        have hid : ec'.inv.left ≫ ec'.hom.left =
            𝟙 (Over.mk (f'.toStableMap.obj.of.obj).curve.toBase).left :=
          congrArg Over.Hom.left ec'.inv_hom_id
        calc (f'.toStableMap.obj.of.obj).map ≫
              Limits.pullback.fst E.variety.structureMap (𝟙 Pt)
            = (ec'.inv.left ≫ ec'.hom.left) ≫ ((f'.toStableMap.obj.of.obj).map ≫
                Limits.pullback.fst E.variety.structureMap (𝟙 Pt)) := by simp [hid]
          _ = ec'.inv.left ≫ c'.left := by
              rw [hceq', ← Category.assoc, ← Category.assoc, hid]
              simp only [Over.id_left, Category.id_comp]
              rfl
      have e2 : (f.toStableMap.obj.of.obj).map ≫
          Limits.pullback.fst E.variety.structureMap (𝟙 Pt) = ec.inv.left ≫ c.left := by
        have hid : ec.inv.left ≫ ec.hom.left =
            𝟙 (Over.mk (f.toStableMap.obj.of.obj).curve.toBase).left :=
          congrArg Over.Hom.left ec.inv_hom_id
        calc (f.toStableMap.obj.of.obj).map ≫
              Limits.pullback.fst E.variety.structureMap (𝟙 Pt)
            = (ec.inv.left ≫ ec.hom.left) ≫ ((f.toStableMap.obj.of.obj).map ≫
                Limits.pullback.fst E.variety.structureMap (𝟙 Pt)) := by simp [hid]
          _ = ec.inv.left ≫ c.left := by
              rw [hceq, ← Category.assoc, ← Category.assoc, hid]
              simp only [Over.id_left, Category.id_comp]
              rfl
      calc (ec.inv.left ≫ ec'.hom.left) ≫ (f'.toStableMap.obj.of.obj).map ≫
            Limits.pullback.fst E.variety.structureMap (𝟙 Pt)
          = ec.inv.left ≫ ec'.hom.left ≫ ((f'.toStableMap.obj.of.obj).map ≫
              Limits.pullback.fst E.variety.structureMap (𝟙 Pt)) := by
            simp [Category.assoc]
        _ = ec.inv.left ≫ c'.left := by
            have hid : ec'.hom.left ≫ ec'.inv.left = 𝟙 (P₁).left :=
              congrArg Over.Hom.left ec'.hom_inv_id
            rw [e1, ← Category.assoc ec'.hom.left ec'.inv.left c'.left, hid]
            simp
        _ = ec.inv.left ≫ c.left := by rw [hcc]
        _ = (f.toStableMap.obj.of.obj).map ≫
            Limits.pullback.fst E.variety.structureMap (𝟙 Pt) := e2.symm
    · rw [Category.assoc, (f'.toStableMap.obj.of.obj).w, heTot,
        (f.toStableMap.obj.of.obj).w]
  let ePr : (f.toStableMap.obj.of.obj) ≅ (f'.toStableMap.obj.of.obj) :=
    PrestableMap.isoMk ePt hmapcomp
  have eQ : q ≅ q' := by
    have ePr' : q.obj.of.obj ≅ q'.obj.of.obj := by
      rw [← hfobj, ← hf'obj]
      exact ePr
    have eSlice : q.obj ≅ q'.obj :=
      Classical.choice (@markedMapSlice_nonempty_iso_of_prestable_iso E.variety.over 2 (Over.mk (𝟙 S)) q.obj q'.obj ePr')
    exact ObjectProperty.isoMk _ eSlice
  let eV : v ≅ v' :=
    (Classical.choice hfw).symm.trans
      (((inclFibre (F := Ms.stack.val) S (𝟙 S)).mapIso eQ).trans (Classical.choice hfw'))
  have hrig : ∀ h : (q.obj.of.obj) ⟶ (q.obj.of.obj), h.curve.hom = 𝟙 _ := by
    rw [← hfobj]
    intro h
    have hcomp : h.curve.hom ≫ (f.toStableMap.obj.of.obj).map =
        (f.toStableMap.obj.of.obj).map := h.hom_comp_map
    have hid : ec.inv.left ≫ ec.hom.left =
        𝟙 (Over.mk (f.toStableMap.obj.of.obj).curve.toBase).left :=
      congrArg Over.Hom.left ec.inv_hom_id
    have hid' : ec.hom.left ≫ ec.inv.left = 𝟙 (P₁).left :=
      congrArg Over.Hom.left ec.hom_inv_id
    have hc : ec.inv.left ≫ c.left = (f.toStableMap.obj.of.obj).map ≫
        Limits.pullback.fst E.variety.structureMap (𝟙 Pt) := by
      rw [hceq, ← Category.assoc, ← Category.assoc, hid]
      simp only [Over.id_left, Category.id_comp]
      rfl
    have h2 : (ec.hom.left ≫ h.curve.hom ≫ ec.inv.left) ≫ c.left = c.left := by
      rw [Category.assoc, Category.assoc, hc,
        ← Category.assoc h.curve.hom (f.toStableMap.obj.of.obj).map, hcomp]
      exact hceq.symm
    have h3 : (c ≫ π).left = 𝟙 (P₁).left := congrArg Over.Hom.left hπc
    have hθ : ec.hom.left ≫ h.curve.hom ≫ ec.inv.left = 𝟙 (P₁).left := by
      calc ec.hom.left ≫ h.curve.hom ≫ ec.inv.left
          = (ec.hom.left ≫ h.curve.hom ≫ ec.inv.left) ≫ (c ≫ π).left :=
            by rw [h3, Category.comp_id]
        _ = ((ec.hom.left ≫ h.curve.hom ≫ ec.inv.left) ≫ c.left) ≫ π.left :=
            (Category.assoc _ _ _).symm
        _ = c.left ≫ π.left := congrArg (· ≫ π.left) h2
        _ = 𝟙 (P₁).left := h3
    calc h.curve.hom
        = (ec.inv.left ≫ ec.hom.left) ≫ h.curve.hom ≫ (ec.inv.left ≫ ec.hom.left) := by
          rw [hid]; simp
      _ = ec.inv.left ≫ (ec.hom.left ≫ h.curve.hom ≫ ec.inv.left) ≫ ec.hom.left := by
          simp only [Category.assoc]
      _ = ec.inv.left ≫ ec.hom.left := by rw [hθ]; simp
      _ = 𝟙 _ := hid
  have hauto : ∀ a : q ⟶ q, a = 𝟙 q := by
    intro a
    apply (ObjectProperty.ι _).map_injective
    apply Core.hom_ext
    apply (ObjectProperty.ι _).map_injective
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    exact hrig _
  have key : ∀ θ : v ⟶ v', θ = eV.hom := by
    intro θ
    let hv : ((inclFibre (F := Ms.stack.val) S (𝟙 S)).obj q) ≅ v := Classical.choice hfw
    let hv' : ((inclFibre (F := Ms.stack.val) S (𝟙 S)).obj q') ≅ v' := Classical.choice hfw'
    let θq := (inclFibre (F := Ms.stack.val) S (𝟙 S)).preimage (hv.hom ≫ θ ≫ hv'.inv)
    have hθq : (inclFibre (F := Ms.stack.val) S (𝟙 S)).map θq = hv.hom ≫ θ ≫ hv'.inv :=
      (inclFibre (F := Ms.stack.val) S (𝟙 S)).map_preimage _
    have hθq2 : θq = eQ.hom :=
      (cancel_mono eQ.inv).mp ((hauto _).trans eQ.hom_inv_id.symm)
    calc θ = hv.inv ≫ (hv.hom ≫ θ ≫ hv'.inv) ≫ hv'.hom := by simp [Category.assoc]
      _ = hv.inv ≫ ((inclFibre (F := Ms.stack.val) S (𝟙 S)).map θq) ≫ hv'.hom := by rw [hθq]
      _ = hv.inv ≫ ((inclFibre (F := Ms.stack.val) S (𝟙 S)).mapIso eQ).hom ≫ hv'.hom := by
          rw [hθq2]; rfl
      _ = eV.hom := rfl
  exact ⟨⟨eV⟩, ⟨fun φ ψ => by rw [key φ, key ψ]⟩⟩

end HodgeAtoms
