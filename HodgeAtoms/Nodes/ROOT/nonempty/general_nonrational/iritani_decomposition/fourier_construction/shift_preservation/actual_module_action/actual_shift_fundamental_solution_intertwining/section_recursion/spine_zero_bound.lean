module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projected_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_spine_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.master_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.prestable_curve_fundamental_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.spine_zero_bound_degree

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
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
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
attribute [local instance high] SubMulAction.mulAction

theorem twoMarkedSpine_zeroBound (V : SmoothProjectiveComplexVariety) (π : V.over ⟶ P₁)
    (s : IntegralSingularHomology 2 (ComplexPoint V.over)) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∀ (f : Stack.GenusZeroStableMap V.over 2 s pt₀),
    let C := Over.mk f.toStableMap.obj.of.obj.curve.toBase
    let m : C ⟶ V.over := Over.homMk (f.toStableMap.obj.of.obj.map ≫
      Limits.pullback.fst V.over.hom (𝟙 Pt))
      (by rw [Category.assoc, Limits.pullback.condition, Category.comp_id]; exact f.toStableMap.obj.of.obj.w)
    ∀ (a : P₁ ⟶ C), IsClosedImmersion a.left → a ≫ m ≫ π = 𝟙 _ →
      Set.range a.left ∈ irreducibleComponents C.left →
      (∀ W ∈ irreducibleComponents C.left, W ≠ Set.range a.left →
        ∃ y, ∀ x ∈ W, (m ≫ π).left x = y) →
      (evAt[V, f, 0] ≫ π.left) ≠ (evAt[V, f, 1] ≫ π.left) →
      ∀ (L : InvertibleSheaf V.scheme) (u : L.obj.presheaf.obj (Opposite.op ⊤)),
      (∀ z : V.scheme, ∃ (U : (P₁).left.Opens)
        (a : L.obj.presheaf.obj (Opposite.op (π.left ⁻¹ᵁ U))),
        z ∈ L.obj.nonvanishingLocus a) →
      evAt[V, f, 0] (default : Pt) ∉ L.obj.nonvanishingLocus u →
      ∀ t : ComplexPoint P₁,
      (Point.map (a ≫ m) t).left (default : Pt) ∈ L.obj.nonvanishingLocus u →
      let d := oneCyclePairing V.structureMap L
        (markedMapPointImageCycle V.over.hom f.toStableMap.obj)
      0 < d ∧ (evAt[V, f, 1] (default : Pt) ∉ L.obj.nonvanishingLocus u → 1 < d) := by
  intro f C m a haClosed haSection haRange haVert haProj L u hgen h0van t ht d
  classical
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  let F := f.toStableMap.obj.of.obj
  letI : PrestableFamily C.hom := F.curve.prestableFamily
  haveI : IsNoetherian (pt₀).left :=
    inferInstanceAs (IsNoetherian (Spec (CommRingCat.of ℂ)))
  have hCnoeth : IsNoetherian C.left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  haveI : V.scheme.Over (Spec (.of ℂ)) := ⟨V.structureMap⟩
  haveI : V.over.left.Over (Spec (.of ℂ)) := ⟨V.over.hom⟩
  letI := hCnoeth
  haveI : Finite (irreducibleComponents C.left) :=
    finite_irreducibleComponents_of_isNoetherian
  haveI : Fintype (irreducibleComponents C.left) := Fintype.ofFinite _
  haveI : ConnectedSpace C.left :=
    (Stacks.AlgebraicGeometry.geometricallyConnected_iff_connectedSpace ℂ C.hom).mp
      inferInstance
  haveI : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
  let M : InvertibleSheaf C.left := (InvertibleSheaf.pullback m.left).obj L
  let sC : Γ(M.obj, ⊤) := m.left.pullbackSections L.obj ⊤ u
  let ιv : ∀ v : irreducibleComponents C.left,
      C.left.irreducibleComponent v.val v.property ⟶ C.left :=
    fun v => C.left.irreducibleComponentι v.val v.property
  let dv : irreducibleComponents C.left → ℤ := fun v =>
    letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
      ⟨ιv v ≫ C.hom⟩
    ((InvertibleSheaf.pullback (ιv v)).obj M).eulerDegree ℂ
  let secv : ∀ v : irreducibleComponents C.left,
      Γ(((InvertibleSheaf.pullback (ιv v)).obj M).obj, ⊤) :=
    fun v => (ιv v).pullbackSections M.obj ⊤ sC
  have hd : d = ∑ v, dv v := by
    have h1 := HilbertGraph.markedMapPoint_fiberEulerDegree_eq_oneCyclePairing
      V.over f.toStableMap.obj L
    have h2 := HilbertGraph.fiberEulerDegree_identity C m.left L
    have h3 := HilbertGraph.prestableCurve_fundamentalCycle_pairing C M
    have h4 := HilbertGraph.prestableCurve_fundamentalCycle_pairing_eq_sum_components C M
    rw [finsum_eq_sum_of_fintype] at h4
    calc d = ((InvertibleSheaf.pullback m.left).obj L).eulerDegree ℂ := h1.symm.trans h2
    _ = ∑ v, dv v := h3.symm.trans h4
  have hcomp : ∀ v : irreducibleComponents C.left,
      letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
        ⟨C.left.irreducibleComponentι v.val v.property ≫ C.hom⟩
      (C.left.irreducibleComponent v.val v.property).IsCurveOver ℂ := by
    intro v
    obtain ⟨ν, h1, -, -, -, -⟩ :=
      component_generic_normalization_is_modification ℂ C.hom v.property
    exact h1
  have hdeg_nonneg : ∀ (v : irreducibleComponents C.left)
      (s : Γ(((InvertibleSheaf.pullback (ιv v)).obj M).obj, ⊤)), s ≠ 0 → 0 ≤ dv v := by
    intro v s hs
    letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
      ⟨ιv v ≫ C.hom⟩
    haveI : (C.left.irreducibleComponent v.val v.property).IsCurveOver ℂ := hcomp v
    haveI : RelativeDimensionLE 1
        ((C.left.irreducibleComponent v.val v.property) ↘ Spec (.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver _
    haveI := finiteDimensional_cohomology_of_isProper ℂ
      (C.left.irreducibleComponent v.val v.property)
      (InvertibleSheaf.trivial (C.left.irreducibleComponent v.val v.property)).obj 0
    haveI := finiteDimensional_cohomology_of_isProper ℂ
      (C.left.irreducibleComponent v.val v.property)
      (InvertibleSheaf.trivial (C.left.irreducibleComponent v.val v.property)).obj 1
    exact InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ _ s hs
  have hdeg_pos : ∀ (v : irreducibleComponents C.left)
      (s : Γ(((InvertibleSheaf.pullback (ιv v)).obj M).obj, ⊤)), s ≠ 0 →
      ∀ ξ : C.left.irreducibleComponent v.val v.property,
      ξ ∉ ((InvertibleSheaf.pullback (ιv v)).obj M).obj.nonvanishingLocus s → 1 ≤ dv v := by
    intro v s hs ξ hξ
    letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
      ⟨ιv v ≫ C.hom⟩
    haveI : (C.left.irreducibleComponent v.val v.property).IsCurveOver ℂ := hcomp v
    haveI : RelativeDimensionLE 1
        ((C.left.irreducibleComponent v.val v.property) ↘ Spec (.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver _
    haveI := finiteDimensional_cohomology_of_isProper ℂ
      (C.left.irreducibleComponent v.val v.property)
      (InvertibleSheaf.trivial (C.left.irreducibleComponent v.val v.property)).obj 0
    haveI := finiteDimensional_cohomology_of_isProper ℂ
      (C.left.irreducibleComponent v.val v.property)
      (InvertibleSheaf.trivial (C.left.irreducibleComponent v.val v.property)).obj 1
    exact twoMarkedSpine_degree_pos_of_vanishes _ s hs ξ hξ
  have hιmem : ∀ (v : irreducibleComponents C.left)
      (ξ : C.left.irreducibleComponent v.val v.property), (ιv v) ξ ∈ v.val := by
    intro v ξ
    have h : (C.left.irreducibleComponentι v.val v.property).base ξ ∈
        Set.range (C.left.irreducibleComponentι v.val v.property).base := ⟨ξ, rfl⟩
    rwa [Stacks.AlgebraicGeometry.range_irreducibleComponentι C.left v.val v.property] at h
  have hmem_comp : ∀ (v : irreducibleComponents C.left) (x : C.left), x ∈ v.val →
      ∃ ξ : C.left.irreducibleComponent v.val v.property, (ιv v) ξ = x := by
    intro v x hx
    rw [← Stacks.AlgebraicGeometry.range_irreducibleComponentι C.left v.val v.property] at hx
    obtain ⟨ξ, hξ⟩ := hx
    exact ⟨ξ, hξ⟩
  have hsec_mem : ∀ (v : irreducibleComponents C.left)
      (ξ : C.left.irreducibleComponent v.val v.property),
      ξ ∈ ((InvertibleSheaf.pullback (ιv v)).obj M).obj.nonvanishingLocus (secv v) ↔
        (ιv v) ξ ∈ M.obj.nonvanishingLocus sC := by
    intro v ξ
    have hl : ((InvertibleSheaf.pullback (ιv v)).obj M).obj.nonvanishingLocus (secv v) =
        (ιv v) ⁻¹ᵁ M.obj.nonvanishingLocus sC :=
      Scheme.Hom.nonvanishingLocus_pullbackSections (M := M.obj) _ _
    rw [hl]
    exact Scheme.Hom.mem_preimage _
  have hsC_mem : ∀ x : C.left, x ∈ M.obj.nonvanishingLocus sC ↔
      m.left x ∈ L.obj.nonvanishingLocus u := by
    intro x
    have hl : M.obj.nonvanishingLocus sC = m.left ⁻¹ᵁ L.obj.nonvanishingLocus u :=
      Scheme.Hom.nonvanishingLocus_pullbackSections (M := L.obj) _ _
    rw [hl]
    exact Scheme.Hom.mem_preimage _
  have hvert_nonneg : ∀ v : irreducibleComponents C.left,
      v.val ≠ Set.range a.left → 0 ≤ dv v := by
    intro v hvne
    obtain ⟨y0, hy0⟩ := haVert v.val v.property hvne
    obtain ⟨ξ0⟩ : Nonempty (C.left.irreducibleComponent v.val v.property) := inferInstance
    obtain ⟨U, b, hb⟩ := hgen (m.left.base ((ιv v).base ξ0))
    have hzU : y0 ∈ U := by
      have h1 : (m ≫ π).left ((ιv v).base ξ0) ∈ U :=
        (Scheme.Hom.mem_preimage _).mp (Scheme.Modules.nonvanishingLocus_le b hb)
      rwa [hy0 _ (hιmem v ξ0)] at h1
    have hle : (⊤ : (C.left.irreducibleComponent v.val v.property).Opens) ≤
        (ιv v ≫ m.left) ⁻¹ᵁ (π.left ⁻¹ᵁ U) := by
      intro ξ _
      have h1 : (m ≫ π).left ((ιv v).base ξ) ∈ U := by
        rw [hy0 _ (hιmem v ξ)]; exact hzU
      exact (Scheme.Hom.mem_preimage _).mpr ((Scheme.Hom.mem_preimage _).mpr h1)
    let sgen : Γ(((InvertibleSheaf.pullback (ιv v ≫ m.left)).obj L).obj, ⊤) :=
      (ιv v ≫ m.left).pullbackSectionsLE L.obj (π.left ⁻¹ᵁ U) ⊤ hle b
    have hsgen_ne : sgen ≠ 0 := by
      intro h0s
      have hmem0 : ξ0 ∈ ((InvertibleSheaf.pullback (ιv v ≫ m.left)).obj L).obj.nonvanishingLocus
          sgen := by
        have hl : ((InvertibleSheaf.pullback (ιv v ≫ m.left)).obj L).obj.nonvanishingLocus
            sgen = ⊤ ⊓ (ιv v ≫ m.left) ⁻¹ᵁ L.obj.nonvanishingLocus b :=
          Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (M := L.obj) _ _ _
        rw [hl]
        exact ⟨trivial, (Scheme.Hom.mem_preimage _).mpr hb⟩
      rw [h0s] at hmem0
      simp at hmem0
    letI : (C.left.irreducibleComponent v.val v.property).Over (Spec (.of ℂ)) :=
      ⟨ιv v ≫ C.hom⟩
    have hdv_eq : dv v =
        ((InvertibleSheaf.pullback (ιv v ≫ m.left)).obj L).eulerDegree ℂ :=
      eulerDegree_pullback_comp (ιv v) m.left L
    rw [hdv_eq]
    haveI : (C.left.irreducibleComponent v.val v.property).IsCurveOver ℂ := hcomp v
    haveI : RelativeDimensionLE 1
        ((C.left.irreducibleComponent v.val v.property) ↘ Spec (.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver _
    haveI := finiteDimensional_cohomology_of_isProper ℂ
      (C.left.irreducibleComponent v.val v.property)
      (InvertibleSheaf.trivial (C.left.irreducibleComponent v.val v.property)).obj 0
    haveI := finiteDimensional_cohomology_of_isProper ℂ
      (C.left.irreducibleComponent v.val v.property)
      (InvertibleSheaf.trivial (C.left.irreducibleComponent v.val v.property)).obj 1
    exact InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ _ sgen hsgen_ne
  let v0 : irreducibleComponents C.left := ⟨Set.range a.left, haRange⟩
  have hspine_ne : secv v0 ≠ 0 := by
    obtain ⟨ξsp, hξsp⟩ := hmem_comp v0 (a.left.base (t.left.base (default : Pt)))
      ⟨t.left.base (default : Pt), rfl⟩
    have hmemsp : ξsp ∈ ((InvertibleSheaf.pullback (ιv v0)).obj M).obj.nonvanishingLocus
        (secv v0) := by
      rw [hsec_mem, hξsp, hsC_mem]
      exact ht
    intro h0s
    rw [h0s] at hmemsp
    simp at hmemsp
  have hdv0_nonneg : 0 ≤ dv v0 := hdeg_nonneg v0 _ hspine_ne
  have hdv_nonneg : ∀ v, 0 ≤ dv v := by
    intro v
    by_cases hv : v = v0
    · rw [hv]; exact hdv0_nonneg
    · exact hvert_nonneg v (fun h => hv (Subtype.ext h))
  haveI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
  obtain ⟨gbar, hgbar⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
      (C.left.irreducibleComponentIdeal (Set.range a.left) haRange) a.left).mpr
        (Set.Subset.refl _)
  have hgbarι : gbar ≫ ιv v0 = a.left := hgbar
  have hgbar_closed : IsClosedImmersion gbar := by
    have hcomp : IsClosedImmersion (gbar ≫ ιv v0) := hgbarι.symm ▸ haClosed
    exact @AlgebraicGeometry.IsClosedImmersion.of_comp_isClosedImmersion _ _ _ gbar (ιv v0)
      (inferInstanceAs
        (IsClosedImmersion (C.left.irreducibleComponentι v0.val v0.property))) hcomp
  have hgbar_surj : Function.Surjective gbar.base := by
    intro c
    have hmem : ∃ p, a.left.base p = (ιv v0).base c := hιmem v0 c
    obtain ⟨p, hp⟩ := hmem
    refine ⟨p, ?_⟩
    have hinj : Function.Injective (ιv v0).base := by
      intro a1 b1 hab
      rw [Scheme.irreducibleComponentι_apply, Scheme.irreducibleComponentι_apply] at hab
      exact Subtype.ext hab
    apply hinj
    have h2 := congrFun (congrArg (·.base) hgbarι) p
    exact h2.trans hp
  haveI : Surjective gbar := ⟨hgbar_surj⟩
  letI : (C.left.irreducibleComponent v0.val v0.property).Over (Spec (.of ℂ)) :=
    ⟨ιv v0 ≫ C.hom⟩
  haveI : (C.left.irreducibleComponent v0.val v0.property).IsCurveOver ℂ := hcomp v0
  haveI : IsClosedImmersion gbar := hgbar_closed
  haveI : AlgebraicGeometry.IsReduced
      (C.left.irreducibleComponentIdeal (Set.range a.left) haRange).subscheme :=
    inferInstanceAs (AlgebraicGeometry.IsReduced
      (C.left.irreducibleComponent (Set.range a.left) haRange))
  haveI : IsIso gbar := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective gbar
  let s1 : Γ(((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).obj, ⊤) :=
    (a.left ≫ m.left).pullbackSections L.obj ⊤ u
  have hs1_ne : s1 ≠ 0 := by
    have hmem1 : (t.left.base (default : Pt)) ∈
        ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).obj.nonvanishingLocus s1 := by
      have hl : ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).obj.nonvanishingLocus
          s1 = (a.left ≫ m.left) ⁻¹ᵁ L.obj.nonvanishingLocus u :=
        Scheme.Hom.nonvanishingLocus_pullbackSections (M := L.obj) _ _
      rw [hl, Scheme.Hom.mem_preimage]
      exact ht
    intro h0s
    rw [h0s] at hmem1
    simp at hmem1
  have hdv0_eq : dv v0 =
      ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).eulerDegree ℂ := by
    have he : gbar ≫ ((C.left.irreducibleComponent v0.val v0.property) ↘ Spec (.of ℂ)) =
        ((P₁).left ↘ Spec (.of ℂ)) := by
      show gbar ≫ (ιv v0 ≫ C.hom) = (P₁).hom
      rw [← Category.assoc gbar (ιv v0) C.hom, hgbarι]
      exact a.w
    calc dv v0 = ((InvertibleSheaf.pullback (ιv v0 ≫ m.left)).obj L).eulerDegree ℂ :=
          eulerDegree_pullback_comp (ιv v0) m.left L
    _ = ((InvertibleSheaf.pullback gbar).obj
          ((InvertibleSheaf.pullback (ιv v0 ≫ m.left)).obj L)).eulerDegree ℂ := by
          rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
            ← LineBundleClass.pullback_mk gbar
              ((InvertibleSheaf.pullback (ιv v0 ≫ m.left)).obj L),
            LineBundleClass.eulerDegree_pullback_of_isIso gbar he]
          rfl
    _ = ((InvertibleSheaf.pullback (gbar ≫ (ιv v0 ≫ m.left))).obj L).eulerDegree ℂ :=
          eulerDegree_pullback_comp gbar (ιv v0 ≫ m.left) L
    _ = ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).eulerDegree ℂ := by
          rw [← Category.assoc gbar (ιv v0) m.left, hgbarι]
  have hqvan_of : ∀ (q : (P₁).left) (ξ : C.left), a.left.base q = ξ →
      ξ ∉ M.obj.nonvanishingLocus sC →
      q ∉ ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).obj.nonvanishingLocus s1 := by
    intro q ξ hq hξvan hqmem
    apply hξvan
    rw [hsC_mem, ← hq]
    have hl : ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj L).obj.nonvanishingLocus
        s1 = (a.left ≫ m.left) ⁻¹ᵁ L.obj.nonvanishingLocus u :=
      Scheme.Hom.nonvanishingLocus_pullbackSections (M := L.obj) _ _
    rw [hl, Scheme.Hom.mem_preimage] at hqmem
    exact hqmem
  have hspine_deg_pos : ∀ ξ ∈ Set.range a.left, ξ ∉ M.obj.nonvanishingLocus sC →
      1 ≤ dv v0 := by
    intro ξ hξrange hξvan
    obtain ⟨q, hq⟩ := hξrange
    have hqvan := hqvan_of q ξ hq hξvan
    haveI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
    haveI : RelativeDimensionLE 1 ((P₁).left ↘ Spec (.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver _
    haveI := finiteDimensional_cohomology_of_isProper ℂ (P₁).left
      (InvertibleSheaf.trivial (P₁).left).obj 0
    haveI := finiteDimensional_cohomology_of_isProper ℂ (P₁).left
      (InvertibleSheaf.trivial (P₁).left).obj 1
    rw [hdv0_eq]
    exact twoMarkedSpine_degree_pos_of_vanishes _ s1 hs1_ne q hqvan
  have hspine_deg_two : ∀ ξ0 ξ1 : C.left, ξ0 ∈ Set.range a.left →
      ξ1 ∈ Set.range a.left → ξ0 ∉ M.obj.nonvanishingLocus sC →
      ξ1 ∉ M.obj.nonvanishingLocus sC →
      (m ≫ π).left ξ0 ≠ (m ≫ π).left ξ1 → 2 ≤ dv v0 := by
    intro ξ0 ξ1 hr0 hr1 hv0 hv1 hne
    obtain ⟨q0, hq0⟩ := hr0
    obtain ⟨q1, hq1⟩ := hr1
    have hq01 : q0 ≠ q1 := by
      intro hqq
      apply hne
      have e0 : (m ≫ π).left ξ0 = q0 := by
        rw [← hq0]
        have h := congrFun (congrArg (·.base) (congrArg Over.Hom.left haSection)) q0
        exact h
      have e1 : (m ≫ π).left ξ1 = q1 := by
        rw [← hq1]
        have h := congrFun (congrArg (·.base) (congrArg Over.Hom.left haSection)) q1
        exact h
      rw [e0, e1, hqq]
    have hq0van := hqvan_of q0 ξ0 hq0 hv0
    have hq1van := hqvan_of q1 ξ1 hq1 hv1
    haveI : (P₁).left.IsCurveOver ℂ := projectiveLine_isCurveOver
    haveI : RelativeDimensionLE 1 ((P₁).left ↘ Spec (.of ℂ)) :=
      relativeDimensionLE_one_of_isCurveOver _
    haveI := finiteDimensional_cohomology_of_isProper ℂ (P₁).left
      (InvertibleSheaf.trivial (P₁).left).obj 0
    haveI := finiteDimensional_cohomology_of_isProper ℂ (P₁).left
      (InvertibleSheaf.trivial (P₁).left).obj 1
    rw [hdv0_eq]
    exact twoMarkedSpine_degree_two_of_vanishes _ s1 hs1_ne hq01 hq0van hq1van
  let xj : Fin 2 → C.left := fun j => F.curve.marking j (default : Pt)
  have hmark : ∀ j, F.curve.marking j ≫ m.left = evAt[V, f, j] := by
    intro j
    show F.curve.marking j ≫ (F.map ≫ Limits.pullback.fst V.structureMap (𝟙 Pt)) = _
    rw [← Category.assoc, PrestableMap.marking_comp_map]
  have hxj_m : ∀ j, m.left (xj j) = evAt[V, f, j] (default : Pt) := by
    intro j
    have h := congrFun (congrArg (·.base) (hmark j)) (default : Pt)
    exact h
  have hxj_proj : ∀ j, (m ≫ π).left (xj j) =
      (evAt[V, f, j] ≫ π.left) (default : Pt) := by
    intro j
    have hcomp2 : F.curve.marking j ≫ (m ≫ π).left = evAt[V, f, j] ≫ π.left := by
      rw [Over.comp_left, ← Category.assoc, hmark j]
    have h := congrFun (congrArg (·.base) hcomp2) (default : Pt)
    exact h
  have hx0van : xj 0 ∉ M.obj.nonvanishingLocus sC := by
    rw [hsC_mem, hxj_m 0]
    exact h0van
  have hx1van_of : evAt[V, f, 1] (default : Pt) ∉ L.obj.nonvanishingLocus u →
      xj 1 ∉ M.obj.nonvanishingLocus sC := by
    intro h1
    rw [hsC_mem, hxj_m 1]
    exact h1
  have charge : ∀ x : C.left, x ∉ M.obj.nonvanishingLocus sC →
      (∃ v : irreducibleComponents C.left, v.val ≠ Set.range a.left ∧
        (∀ ξ ∈ v.val, (m ≫ π).left ξ = (m ≫ π).left x) ∧ 1 ≤ dv v) ∨
      (∃ ξ ∈ Set.range a.left, ξ ∉ M.obj.nonvanishingLocus sC ∧
        (m ≫ π).left ξ = (m ≫ π).left x) := by
    intro x hxvan
    classical
    let Zpred : irreducibleComponents C.left → Prop := fun v => secv v = 0 ∧
      (v = v0 ∨ ∀ ξ ∈ v.val, (m ≫ π).left ξ = (m ≫ π).left x)
    let Zset : Set C.left := ⋃ v : {v // Zpred v}, v.val.val
    have hZne0 : ∀ v, Zpred v → v ≠ v0 := by
      intro v hv hvv
      exact hspine_ne (hvv ▸ hv.1)
    have hZvan : ∀ ξ ∈ Zset, ξ ∉ M.obj.nonvanishingLocus sC := by
      intro ξ hξ
      obtain ⟨⟨v, hv⟩, hξv⟩ := Set.mem_iUnion.mp hξ
      obtain ⟨ξv, hξv'⟩ := hmem_comp v ξ hξv
      intro hmem
      have h1 : ξv ∈ ((InvertibleSheaf.pullback (ιv v)).obj M).obj.nonvanishingLocus
          (secv v) := (hsec_mem v ξv).mpr (hξv' ▸ hmem)
      rw [hv.1] at h1
      simp at h1
    by_cases hxZ : x ∈ Zset
    · have hclaim : (∃ ξ, ξ ∈ Set.range a.left ∧ ξ ∈ Zset) ∨
          (∃ v : irreducibleComponents C.left, v ≠ v0 ∧
            (∀ ξ ∈ v.val, (m ≫ π).left ξ = (m ≫ π).left x) ∧ secv v ≠ 0 ∧
            (v.val ∩ Zset).Nonempty) := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨hcon1, hcon2⟩ := hcon
        have hZclosed : IsClosed Zset := by
          apply isClosed_iUnion_of_finite
          intro v
          exact isClosed_of_mem_irreducibleComponents _ v.val.property
        have hcompl : Zsetᶜ = ⋃ v : {v // ¬Zpred v}, v.val.val := by
          ext ξ
          constructor
          · intro hξ
            have hξmem : ξ ∈ ⋃₀ irreducibleComponents C.left := by
              rw [sUnion_irreducibleComponents]; exact Set.mem_univ ξ
            obtain ⟨W, hW, hξW⟩ := Set.mem_sUnion.mp hξmem
            have hW' : ¬Zpred ⟨W, hW⟩ := by
              intro hWp
              exact hξ (Set.mem_iUnion.mpr ⟨⟨⟨W, hW⟩, hWp⟩, hξW⟩)
            exact Set.mem_iUnion.mpr ⟨⟨⟨W, hW⟩, hW'⟩, hξW⟩
          · intro hξ
            obtain ⟨⟨vsub, hvsub⟩, hξv⟩ := Set.mem_iUnion.mp hξ
            intro hξZ
            obtain ⟨⟨w, hw⟩, hξw⟩ := Set.mem_iUnion.mp hξZ
            have hwne : w ≠ v0 := hZne0 w hw
            have hwx : (m ≫ π).left ξ = (m ≫ π).left x :=
              (hw.2.resolve_left hwne) ξ hξw
            by_cases hv0 : vsub = v0
            · apply hcon1 ξ _ hξZ
              have hξv' : ξ ∈ vsub.val := hξv
              rw [hv0] at hξv'
              exact hξv'
            · obtain ⟨yv, hyv⟩ := haVert vsub.val vsub.property
                (fun h => hv0 (Subtype.ext h))
              have hconst : ∀ ξ' ∈ vsub.val, (m ≫ π).left ξ' =
                  (m ≫ π).left x := by
                intro ξ' hξ'
                rw [hyv ξ' hξ']
                rw [hyv ξ hξv] at hwx
                exact hwx
              have hsecv : secv vsub ≠ 0 := by
                intro h0s
                exact hvsub ⟨h0s, Or.inr hconst⟩
              have hempty := hcon2 vsub hv0 hconst hsecv
              exact (Set.eq_empty_iff_forall_notMem.mp hempty ξ) ⟨hξv, hξZ⟩
        have hZopen : IsOpen Zset := by
          have hc : IsClosed Zsetᶜ := by
            rw [hcompl]
            apply isClosed_iUnion_of_finite
            intro v
            exact isClosed_of_mem_irreducibleComponents _ v.val.property
          rw [← compl_compl Zset, isOpen_compl_iff]
          exact hc
        have hZuniv : Zset = Set.univ := IsClopen.eq_univ ⟨hZclosed, hZopen⟩ ⟨x, hxZ⟩
        exact hcon1 (a.left.base (t.left.base (default : Pt)))
          ⟨t.left.base (default : Pt), rfl⟩ (hZuniv ▸ Set.mem_univ _)
      cases hclaim with
      | inl hc =>
        obtain ⟨ξ, hξrange, hξZ⟩ := hc
        right
        refine ⟨ξ, hξrange, hZvan ξ hξZ, ?_⟩
        obtain ⟨⟨w, hw⟩, hξw⟩ := Set.mem_iUnion.mp hξZ
        exact (hw.2.resolve_left (hZne0 w hw)) ξ hξw
      | inr hc =>
        obtain ⟨v, hvne, hconst, hsecv, ⟨ξ, hξv, hξZ⟩⟩ := hc
        left
        refine ⟨v, fun h => hvne (Subtype.ext h), hconst, ?_⟩
        obtain ⟨ξv, hξv'⟩ := hmem_comp v ξ hξv
        have hξvvan : ξv ∉ ((InvertibleSheaf.pullback (ιv v)).obj M).obj.nonvanishingLocus
            (secv v) := by
          rw [hsec_mem, hξv']
          exact hZvan ξ hξZ
        exact hdeg_pos v _ hsecv ξv hξvvan
    · have hξmem : x ∈ ⋃₀ irreducibleComponents C.left := by
        rw [sUnion_irreducibleComponents]; exact Set.mem_univ x
      obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hξmem
      let v : irreducibleComponents C.left := ⟨W, hW⟩
      have hnv : ¬Zpred v := by
        intro hv
        exact hxZ (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hxW⟩)
      by_cases hv0 : v = v0
      · right
        refine ⟨x, ?_, hxvan, rfl⟩
        show x ∈ v0.val
        rw [← hv0]
        exact hxW
      · left
        obtain ⟨yv, hyv⟩ := haVert v.val v.property (fun h => hv0 (Subtype.ext h))
        have hconst : ∀ ξ ∈ v.val, (m ≫ π).left ξ = (m ≫ π).left x := by
          intro ξ hξ
          rw [hyv ξ hξ, hyv x hxW]
        have hsecv : secv v ≠ 0 := by
          intro h0s
          exact hnv ⟨h0s, Or.inr hconst⟩
        refine ⟨v, fun h => hv0 (Subtype.ext h), hconst, ?_⟩
        obtain ⟨ξv, hξv'⟩ := hmem_comp v x hxW
        have hξvvan : ξv ∉ ((InvertibleSheaf.pullback (ιv v)).obj M).obj.nonvanishingLocus
            (secv v) := by
          rw [hsec_mem, hξv']
          exact hxvan
        exact hdeg_pos v _ hsecv ξv hξvvan
  have hproj_ne : (m ≫ π).left (xj 0) ≠ (m ≫ π).left (xj 1) := by
    intro hEq
    have evSec : ∀ j : Fin 2, (evAt[V, f, j] ≫ π.left) ≫ (P₁).hom = 𝟙 Pt := by
      intro j
      have h1 : evAt[V, f, j] ≫ V.over.hom = 𝟙 Pt := by
        show (F.ev j ≫ Limits.pullback.fst V.over.hom (𝟙 Pt)) ≫ V.over.hom = 𝟙 Pt
        rw [Category.assoc, Limits.pullback.condition]
        exact F.ev_comp j
      rw [Category.assoc, π.w]
      exact h1
    let z0 : Point ℂ P₁ := Over.homMk (evAt[V, f, 0] ≫ π.left) (evSec 0)
    let z1 : Point ℂ P₁ := Over.homMk (evAt[V, f, 1] ≫ π.left) (evSec 1)
    have hunder : ∀ g : Pt ⟶ (P₁).left, ∀ h : g ≫ (P₁).hom = 𝟙 Pt,
        AlgebraicGeometry.Point.underlying (Over.homMk g h) = g (default : Pt) := by
      intro g h
      have h1 := AlgebraicGeometry.SpecToEquivOfLocalRing_apply_fst (P₁).left (CommRingCat.of ℂ) g
      show ((AlgebraicGeometry.SpecToEquivOfLocalRing (P₁).left (CommRingCat.of ℂ)) g).fst =
        g (default : Pt)
      rw [h1]
      exact congrArg _ (Subsingleton.elim _ _)
    haveI : LocallyOfFiniteType (P₁).hom := inferInstanceAs
      (LocallyOfFiniteType (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))))
    have hz : z0 = z1 := by
      apply AlgebraicGeometry.ComplexPoint.underlying_injective_of_locallyOfFiniteType
      show AlgebraicGeometry.Point.underlying
          (Over.homMk (evAt[V, f, 0] ≫ π.left) (evSec 0)) =
        AlgebraicGeometry.Point.underlying
          (Over.homMk (evAt[V, f, 1] ≫ π.left) (evSec 1))
      rw [hunder _ (evSec 0), hunder _ (evSec 1), ← hxj_proj 0, ← hxj_proj 1]
      exact hEq
    exact haProj (congrArg Over.Hom.left hz)
  have hpair : ∀ {u w : irreducibleComponents C.left}, u ≠ w →
      dv u + dv w ≤ ∑ v, dv v := by
    intro u w huw
    rw [← Finset.sum_pair huw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => hdv_nonneg x)
  obtain hc0 := charge (xj 0) hx0van
  have hdpos : 0 < d := by
    rw [hd]
    cases hc0 with
    | inl hc =>
      obtain ⟨v, -, -, hv1⟩ := hc
      exact lt_of_lt_of_le zero_lt_one
        (le_trans hv1 (Finset.single_le_sum (fun w _ => hdv_nonneg w) (Finset.mem_univ v)))
    | inr hc =>
      obtain ⟨ξ, hξr, hξv, -⟩ := hc
      exact lt_of_lt_of_le zero_lt_one
        (le_trans (hspine_deg_pos ξ hξr hξv)
          (Finset.single_le_sum (fun w _ => hdv_nonneg w) (Finset.mem_univ v0)))
  refine ⟨hdpos, fun h1van => ?_⟩
  have hx1van := hx1van_of h1van
  obtain hc1 := charge (xj 1) hx1van
  rw [hd]
  cases hc0 with
  | inl hc0 =>
    obtain ⟨v0c, hv0ne, hconst0, hv01⟩ := hc0
    cases hc1 with
    | inl hc1 =>
      obtain ⟨v1c, hv1ne, hconst1, hv11⟩ := hc1
      have hne : v0c ≠ v1c := by
        intro hvv
        obtain ⟨ξp⟩ : Nonempty (C.left.irreducibleComponent v0c.val v0c.property) :=
          inferInstance
        apply hproj_ne
        have hmem1 : (ιv v0c).base ξp ∈ v1c.val := by
          rw [← hvv]; exact hιmem v0c ξp
        rw [← hconst0 _ (hιmem v0c ξp)]
        exact hconst1 _ hmem1
      have hle := hpair hne
      omega
    | inr hc1 =>
      obtain ⟨ξ1, hξ1r, hξ1v, -⟩ := hc1
      have hne : v0c ≠ v0 := fun h => hv0ne (congrArg Subtype.val h)
      have hle := hpair hne
      have hsp := hspine_deg_pos ξ1 hξ1r hξ1v
      omega
  | inr hc0 =>
    obtain ⟨ξ0, hξ0r, hξ0v, hξ0proj⟩ := hc0
    cases hc1 with
    | inl hc1 =>
      obtain ⟨v1c, hv1ne, -, hv11⟩ := hc1
      have hne : v0 ≠ v1c := fun h => hv1ne (congrArg Subtype.val h).symm
      have hle := hpair hne
      have hsp := hspine_deg_pos ξ0 hξ0r hξ0v
      omega
    | inr hc1 =>
      obtain ⟨ξ1, hξ1r, hξ1v, hξ1proj⟩ := hc1
      have h2 := hspine_deg_two ξ0 ξ1 hξ0r hξ1r hξ0v hξ1v (by
        rw [hξ0proj, hξ1proj]; exact hproj_ne)
      have hle := Finset.single_le_sum (fun w _ => hdv_nonneg w) (Finset.mem_univ v0)
      omega

end HodgeAtoms
