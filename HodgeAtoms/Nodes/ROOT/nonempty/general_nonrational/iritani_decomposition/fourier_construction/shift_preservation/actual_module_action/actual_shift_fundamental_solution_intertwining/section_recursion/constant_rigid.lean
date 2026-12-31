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

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.spine_zero_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.spine_iso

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

/-- A stable map in the class of the constant sections over a fixed component, with both ends on
that component, is the constant section over a point of the component: its curve is the projective
line and its map is the constant section. -/
@[blueprint "HodgeAtoms.seidelConstantSection_rigid"]
theorem seidelConstantSection_rigid (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let E := seidelVarietyOf k W[X, I] (masterTarget_action_coordinates g)
    let sec : EquivariantNumericalCurveGroup (W[X, I]).over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
        (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k)
    ∀ ε : effectiveNumericalCurveClasses E.variety.structureMap, E.IsSectionClass ε sec →
      ∀ s ∈ representedStableMapHomologyClasses E.variety.over ε,
      ∀ f : Stack.GenusZeroStableMap E.variety.over 2 s pt₀,
        (∃ x y : ComplexPoint Fc[g, j].1,
          evAt[E.variety, f, 0] =
            (E.points (seidelFibreZero k F[X, I] (x ≫ Fc[g, j].2))).left ∧
          evAt[E.variety, f, 1] =
            (E.points (seidelFibreInfinity k F[X, I] (y ≫ Fc[g, j].2))).left) →
        ∃ (p : ComplexPoint Fc[g, j].1) (c : P₁ ⟶ E.variety.over)
          (e : P₁ ≅ Over.mk f.toStableMap.obj.of.obj.curve.toBase),
          (∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
            E.points (seidelMk k v (p ≫ Fc[g, j].2))) ∧
          c.left = e.hom.left ≫ f.toStableMap.obj.of.obj.map ≫
            Limits.pullback.fst E.variety.structureMap (𝟙 Pt) ∧
          evAt[E.variety, f, 0] =
            (E.points (seidelFibreZero k F[X, I] (p ≫ Fc[g, j].2))).left ∧
          evAt[E.variety, f, 1] =
            (E.points (seidelFibreInfinity k F[X, I] (p ≫ Fc[g, j].2))).left := by
  intro E sec ε hε s hs f hends
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  obtain ⟨π, hπ⟩ := seidelAlgebraicProjection E
  have hd : oneCyclePairing E.variety.structureMap
      ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
      (markedMapPointImageCycle E.variety.over.hom f.toStableMap.obj) = 1 := by
    obtain ⟨φ, hφ, c0, hc0mem, -, hc0borel, hsec⟩ := (E.isSectionClass_iff ε sec).mp hε
    have hc0mem' := hc0mem
    simp only [representedStableMapHomologyClasses, Set.mem_setOf_eq] at hc0mem'
    obtain ⟨n0, F0, -⟩ := hc0mem'
    have hne : (![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j
        ≠ .whole := by
      fin_cases j <;> simp
    have hsum : masterCocharacterHom X I r hr hcodim g sec = k := by
      rw [masterCocharacterHom_apply]
      show masterCocharacter (masterCurveCoordinates X.over I r hr hcodim g
        ((masterCurveCoordinates X.over I r hr hcodim g).symm
          (masterSectionClass (![MasterFixedComponent.X, .Z, .Xt] j) k))) = k
      rw [AddEquiv.apply_symm_apply]
      exact masterSectionClass_cocharacter _ _ hne
    have hw : equivariantWeightOnePairing (masterEquivariantTarget X I).over
        (QuotientAddGroup.mk ⟨_, hc0borel⟩) = (k : ℂ) := by
      rw [hsec, ← masterCocharacterHom_cast_eq X I r hr hcodim g]
      exact congrArg (fun a : ℤ => (a : ℂ)) hsum
    have hdvd := masterSeidelProjectedDegree_dvd X I g k k E π hπ φ hφ c0 hc0borel hw n0 F0
    have hdnn : 0 ≤ oneCyclePairing E.variety.structureMap
        ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
        (markedMapPointImageCycle E.variety.over.hom F0.toStableMap.obj) := hdvd.1
    have hddvd : oneCyclePairing E.variety.structureMap
        ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
        (markedMapPointImageCycle E.variety.over.hom F0.toStableMap.obj) ∣ k := hdvd.2
    have hd0 : oneCyclePairing E.variety.structureMap
        ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
        (markedMapPointImageCycle E.variety.over.hom F0.toStableMap.obj) = 1 := by
      rcases hk with rfl | rfl
      · exact Int.eq_one_of_dvd_one hdnn (dvd_neg.mp hddvd)
      · exact Int.eq_one_of_dvd_one hdnn hddvd
    have hmkf := quotient_mk_markedMapPointImageCycle_eq E.variety ε f hs
    have hmk0 := quotient_mk_markedMapPointImageCycle_eq E.variety ε F0 hc0mem
    have hsub := (QuotientAddGroup.eq_iff_sub_mem).mp (hmk0.trans hmkf.symm)
    have hker := (AddSubgroup.mem_iInf.mp hsub)
      ((InvertibleSheaf.pullback π.left).obj projectiveLineO1)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at hker
    rw [← hker]
    exact hd0
  obtain ⟨j₀, hjimm, hjfimm, hjπ, hrange, hjconst⟩ :=
    degreeOneMarkedSection E.variety.over π f.toStableMap.obj hd
  obtain ⟨x, y, hx, hy⟩ := hends
  let C := Over.mk f.toStableMap.obj.of.obj.curve.toBase
  let m : C ⟶ E.variety.over := Over.homMk (f.toStableMap.obj.of.obj.map ≫
    Limits.pullback.fst E.variety.over.hom (𝟙 Pt))
    (by rw [Category.assoc, Limits.pullback.condition, Category.comp_id]; exact f.toStableMap.obj.of.obj.w)
  let p : F[X, I] := x ≫ Fc[g, j].2
  let q : F[X, I] := y ≫ Fc[g, j].2
  have hn : (![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j ≠ .whole := by
    fin_cases j <;> simp
  have hp : ∀ t : ℂˣ, t • p = p := fun t =>
    (seidelMasterComponent_properties g _ hn).2 pt₀ x (ClosedPointAction.pointsEquiv.symm t)
  have hq : ∀ t : ℂˣ, t • q = q := fun t =>
    (seidelMasterComponent_properties g _ hn).2 pt₀ y (ClosedPointAction.pointsEquiv.symm t)
  obtain ⟨c, hc⟩ := seidelFixedSpineMap E p hp
  let z₀ := E.points (seidelFibreZero k F[X, I] p)
  let z₁ := E.points (seidelFibreInfinity k F[X, I] q)
  have hz₀ : Point.map π z₀ = projectivizationToComplexPoint (n := 1)
      (Projectivization.mk' ℂ seidelZeroVector) := by
    rw [hπ]; unfold z₀; rw [E.points.symm_apply_apply, seidelProjection_fibreZero]
  have hz₁ : Point.map π z₁ = projectivizationToComplexPoint (n := 1)
      (Projectivization.mk' ℂ seidelInfinityVector) := by
    rw [hπ]; unfold z₁; rw [E.points.symm_apply_apply, seidelProjection_fibreInfinity]
  have hsep : (evAt[E.variety, f, 0] ≫ π.left) ≠ (evAt[E.variety, f, 1] ≫ π.left) := by
    rw [hx, hy]
    intro h
    have h' : Point.map π z₀ = Point.map π z₁ := Over.OverMorphism.ext h
    obtain ⟨e, he⟩ := projectiveLineCoordinateHomeomorph 1
    rw [hz₀, hz₁, ← he, ← he] at h'
    exact projectivization_mk'_seidelZeroVector_ne_seidelInfinityVector (e.injective h')
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  have hc' : ∀ v : SeidelVector,
      Point.map (j₀ ≫ m) (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p) := by
    intro v
    let t := vectorToComplexPoint (n := 1) v.val v.property
    let z := Point.map (j₀ ≫ m) t
    have hz : Point.map π z = t := by
      change (t ≫ j₀ ≫ m) ≫ π = t
      rw [Category.assoc, Category.assoc, hjπ, Category.comp_id]
    by_contra hne
    obtain ⟨L, u, hgen, hu, hu₀, hdeg⟩ :=
      seidelCoordinateDivisor hk W[X, I] E π hπ p q hp hq c hc
        (masterTwoWeightSeparation X I g j x y) v z hz hne
    have h := twoMarkedSpine_zeroBound E.variety π s f j₀ hjimm hjπ hrange hjconst
      hsep L u hgen (by rw [hx]; exact hu₀) t hu
    dsimp only at h hdeg
    rw [seidelConstantSection_degree X I r hr hcodim g k hk j ε hε s hs f x c hc L] at h
    rcases hdeg with hle | ⟨hle, hu₁⟩
    · exact (not_lt_of_ge hle) h.1
    · exact (not_lt_of_ge hle) (h.2 (by rw [hy]; exact hu₁))
  have hi : IsIso j₀ := twoMarkedSpine_isIso E.variety π s f j₀ hjimm hjπ hrange hjconst
    hsep (seidelConstantSection_degree X I r hr hcodim g k hk j ε hε s hs f x (j₀ ≫ m) hc')
  refine ⟨x, j₀ ≫ m, asIso j₀, hc', ?_, hx, ?_⟩
  · rfl
  · have hret : (m ≫ π) ≫ j₀ = 𝟙 _ := by
      rw [← cancel_epi j₀, ← Category.assoc, hjπ, Category.id_comp, Category.comp_id]
    have h1 : (z₁ ≫ π) ≫ (j₀ ≫ m) = z₁ := by
      apply Over.OverMorphism.ext
      change (z₁.left ≫ π.left) ≫ j₀.left ≫ m.left = z₁.left
      have hv : z₁.left = f.toStableMap.obj.of.obj.curve.marking 1 ≫ m.left := by
        rw [← show evAt[E.variety, f, 1] = z₁.left from hy]
        exact (PrestableMap.marking_comp_map_assoc f.toStableMap.obj.of.obj 1 _).symm
      have hr' := congrArg Over.Hom.left hret
      change (m.left ≫ π.left) ≫ j₀.left = 𝟙 _ at hr'
      rw [hv]
      simp only [Category.assoc]
      rw [← Category.assoc π.left, ← Category.assoc m.left, ← Category.assoc m.left, hr',
        Category.id_comp]
    rw [hy]
    change z₁.left = _
    have h2 : z₁ ≫ π = vectorToComplexPoint (n := 1) seidelInfinityVector.val
        seidelInfinityVector.property := hz₁
    rw [h2] at h1
    exact congrArg Over.Hom.left (h1.symm.trans ((hc' seidelInfinityVector).trans
      (congrArg E.points (seidelFibreInfinity_apply _ _ _).symm)))

end HodgeAtoms
