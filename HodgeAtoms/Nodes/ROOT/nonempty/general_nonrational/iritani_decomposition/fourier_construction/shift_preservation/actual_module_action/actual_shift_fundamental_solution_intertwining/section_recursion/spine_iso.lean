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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.component_degree_sum_eq_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.noncontracted_component_degree_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.field_irreducible.reducible_genus_zero_two_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.prestable_curve_fundamental_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import StacksFrontier.AlgebraicGeometry.Spaces.UniversalHomeomorphismRepresentable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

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

theorem twoMarkedSpine_isIso (V : SmoothProjectiveComplexVariety) (π : V.over ⟶ P₁)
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
      letI : (P₁).left.Over S := ⟨(P₁).hom⟩
      (∀ L : InvertibleSheaf V.scheme,
        oneCyclePairing V.structureMap L
          (markedMapPointImageCycle V.over.hom f.toStableMap.obj) =
        InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (a ≫ m).left).obj L)) →
      IsIso a := by
  intro f C m a haClosed haSec haRange _haVert haMarks hDeg
  classical
  letI : LocallyOfFiniteType ((pt₀).hom) := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  letI : (P₁).left.Over (Spec (.of ℂ)) := ⟨(P₁).hom⟩
  letI : V.scheme.Over (Spec (.of ℂ)) := ⟨V.structureMap⟩
  letI : V.over.left.Over (Spec (.of ℂ)) := ⟨V.structureMap⟩
  haveI : IsProper (V.scheme ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper V.structureMap)
  let F0 : TauCeti.AlgebraicGeometry.PrestableMap
      (Limits.pullback.snd V.over.hom (𝟙 (Spec (.of ℂ)))) 2 :=
    f.toStableMap.obj.of.obj
  haveI : PrestableFamily F0.curve.toBase := F0.curve.prestableFamily
  haveI : PrestableFamily C.hom := (f.toStableMap.obj.of.obj).curve.prestableFamily
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  letI : F0.curve.total.Over (Spec (.of ℂ)) := ⟨F0.curve.toBase⟩
  haveI : IsNoetherian F0.curve.total :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian F0.curve.toBase
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace F0.curve.toBase }
  haveI : IsNoetherian C.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian F0.curve.toBase
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace F0.curve.toBase }
  have hGenusZero : Stack.GenusZero F0.curve.toBase := f.toStableMap.obj.of.property
  have hStab : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap F0 :=
    f.toStableMap.property
  obtain ⟨H0, hH0⟩ := exists_isVeryAmple_smoothProjectiveComplexVariety V
  obtain ⟨N, i, hiClosed, -⟩ := isVeryAmple_exists_closedImmersion_standardProjectiveO1 V H0 hH0
  haveI : IsClosedImmersion i.left := hiClosed
  let FΩ := F0.pullback (𝟙 Pt)
  letI : FΩ.curve.total.Over (Spec (.of ℂ)) := ⟨FΩ.curve.toBase⟩
  letI : (Limits.pullback F0.curve.toBase (𝟙 Pt)).Over (Spec (.of ℂ)) :=
    ⟨Limits.pullback.snd F0.curve.toBase (𝟙 Pt)⟩
  have : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  have : IsLocallyNoetherian FΩ.curve.total :=
    LocallyOfFiniteType.isLocallyNoetherian FΩ.curve.toBase
  have : CompactSpace FΩ.curve.total :=
    QuasiCompact.compactSpace_of_compactSpace FΩ.curve.toBase
  have : IsNoetherian FΩ.curve.total := {}
  have hFinIrr : (irreducibleComponents FΩ.curve.total).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let s : Finset (TopologicalSpace.Closeds FΩ.curve.total) :=
    hFinIrr.toFinset.attach.image fun E =>
      ⟨E.1, isClosed_of_mem_irreducibleComponents E.1 (hFinIrr.mem_toFinset.mp E.2)⟩
  have hs_mem : ∀ E : TopologicalSpace.Closeds FΩ.curve.total,
      E ∈ s ↔ (E : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total := by
    intro E
    simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨Z, hZ, hEq⟩; cases E; cases hEq; exact hZ
    · intro hE; exact ⟨E.1, hE, by cases E; rfl⟩
  have hs_nonempty : s.Nonempty := by
    obtain ⟨x⟩ : Nonempty FΩ.curve.total := FΩ.curve.toBase.surjective.nonempty
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents FΩ.curve.total :=
      irreducibleComponent_mem_irreducibleComponents x
    exact ⟨⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩, (hs_mem _).mpr hZ⟩
  have hs_cover : s.sup id = ⊤ := by
    apply top_unique
    intro x _
    let Z := irreducibleComponent x
    have hZ : Z ∈ irreducibleComponents FΩ.curve.total :=
      irreducibleComponent_mem_irreducibleComponents x
    let Zc : TopologicalSpace.Closeds FΩ.curve.total :=
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩
    exact (Finset.le_sup (f := id) ((hs_mem Zc).mpr hZ)) (mem_irreducibleComponent : x ∈ Z)
  have h_nodal :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      F0.curve.toBase ℂ (𝟙 Pt)
  have hRedD : AlgebraicGeometry.IsReduced FΩ.curve.total := h_nodal.1
  have hDimD : ∀ Z ∈ irreducibleComponents FΩ.curve.total,
      topologicalKrullDim {x : FΩ.curve.total // x ∈ Z} = 1 := h_nodal.2.1
  have hCompletedD : ∀ (x : FΩ.curve.total), IsClosed ({x} : Set FΩ.curve.total) →
      ∀ [_hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime]
        [Alg : Algebra ℂ (FΩ.curve.total.presheaf.stalk x)],
      Alg = RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of ℂ) (FΩ.curve.toBase x)).inv.hom.comp
          (algebraMap ℂ (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) →
      (Nonempty (AlgEquiv ℂ
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries ℂ)) ∨
        Nonempty (AlgEquiv ℂ
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x))
          (MvPowerSeries (Fin 2) ℂ ⧸
            Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := ℂ) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := ℂ) 1} :
                Set (MvPowerSeries (Fin 2) ℂ))))) := by
    intro x hx _ Alg hAlg; subst hAlg; exact h_nodal.2.2 x hx
  have hCompletedNew : ∀ (x : FΩ.curve.total),
      (x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» ℂ FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))) ∨
      (IsClosed ({x} : Set FΩ.curve.total) →
        letI := FΩ.curve.toBase.stalkAlgebra x
        Nonempty (AlgEquiv ℂ
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries ℂ))) := by
    intro x
    by_cases hmem : x ∈ Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» ℂ FΩ.curve.total FΩ.curve.toBase => (q.1 : FΩ.curve.total))
    · exact Or.inl hmem
    · refine Or.inr fun hx => ?_
      have hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime := (FΩ.curve.toBase x).isPrime
      let _hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime := hPrime
      let _hAlg : Algebra ℂ (FΩ.curve.total.presheaf.stalk x) :=
        RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of ℂ) (FΩ.curve.toBase x)).inv.hom.comp
            (algebraMap ℂ (Localization.AtPrime (FΩ.curve.toBase x).asIdeal))))
      have hEq : FΩ.curve.toBase.stalkAlgebra x =
          RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
            ((Spec.stalkIso (CommRingCat.of ℂ) (FΩ.curve.toBase x)).inv.hom.comp
              (algebraMap ℂ (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) := by
        apply Algebra.algebra_ext
        intro r
        rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
        have hcomp :
            CommRingCat.ofHom (algebraMap ℂ (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)) ≫
              (Spec.stalkIso (CommRingCat.of ℂ) (FΩ.curve.toBase x)).inv ≫
                FΩ.curve.toBase.stalkMap x =
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ FΩ.curve.toBase.app ⊤ ≫
              FΩ.curve.total.presheaf.germ (FΩ.curve.toBase ⁻¹ᵁ ⊤) x trivial :=
          (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of ℂ) (FΩ.curve.toBase x)
            (FΩ.curve.toBase.stalkMap x)).trans
            (congrArg ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ ·)
              (Scheme.Hom.germ_stalkMap FΩ.curve.toBase ⊤ x trivial))
        exact (congrArg (fun f => f.hom r) hcomp).symm
      rcases hCompletedD x hx rfl with hsmooth | hnode
      · exact hEq.symm ▸ hsmooth
      · exact False.elim (hmem ⟨⟨x, hx, hnode⟩, rfl⟩)
  let H : InvertibleSheaf V.scheme :=
    (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
  let aΩ : TauCeti.AlgebraicGeometry.LineBundleClass
      (Limits.pullback (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt)) :=
    TauCeti.AlgebraicGeometry.LineBundleClass.pullback
      (Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫ Limits.pullback.fst V.over.hom (𝟙 Pt))
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)
  haveI : IsProper m.left := by
    haveI : IsSeparated (V.scheme ↘ Spec (.of ℂ)) := inferInstance
    haveI : IsProper (m.left ≫ (V.scheme ↘ Spec (.of ℂ))) := by
      change IsProper (m.left ≫ V.over.hom)
      rw [m.w]
      infer_instance
    exact IsProper.of_comp m.left (V.scheme ↘ Spec (.of ℂ))
  have hmk : markedMapPointImageCycle V.over.hom f.toStableMap.obj = Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle m.left := by
    apply Subtype.ext
    ext y
    have h1 : (markedMapPointImageCycle V.over.hom f.toStableMap.obj).1 y =
        ∑ᶠ x ∈ {x | (F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt)) x = y ∧
          closure {x} ∈ irreducibleComponents F0.curve.total ∧ Order.height x = 1 ∧
          Order.height ((F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt)) x) = 1},
        ((F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt)).residueDegree x : ℤ) :=
      markedMapPointImageCycle_apply V.over.hom f.toStableMap.obj y
    rw [h1, Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle_apply]
    rfl
  have hpair : oneCyclePairing V.structureMap H (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle m.left) =
      ((InvertibleSheaf.pullback m.left).obj H).eulerDegree ℂ := by
    have hpush : (⟨AlgebraicCycle.map m.left (fun x : C.left => Order.height x)
          (fun y : V.scheme => Order.height y)
          (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (𝟙 C.left)).1,
        HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properCycleMap_support m.left m.w
          (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (𝟙 C.left))⟩ :
        oneCycleGroup V.scheme) =
        Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle m.left := by
      apply Subtype.ext
      show AlgebraicCycle.map m.left (fun x : C.left => Order.height x)
          (fun y : V.scheme => Order.height y)
          (AlgebraicCycle.map (𝟙 C.left) (fun x : C.left => Order.height x)
            (fun x : C.left => Order.height x)
            (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle C.left)) =
        AlgebraicCycle.map m.left (fun x : C.left => Order.height x)
          (fun y : V.scheme => Order.height y)
          (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.fundamentalCycle C.left)
      rw [AlgebraicCycle.map_id]
    have h1 := oneCyclePairing_pushforward m.left m.w H
      (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (𝟙 C.left))
    have h1' : oneCyclePairing V.structureMap H
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle m.left) =
        oneCyclePairing C.hom ((InvertibleSheaf.pullback m.left).obj H)
          (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle (𝟙 C.left)) := by
      rw [← hpush]
      exact h1
    have h2 := HilbertGraph.prestableCurve_fundamentalCycle_pairing C
      ((InvertibleSheaf.pullback m.left).obj H)
    exact h1'.trans h2
  have hDegH : ((InvertibleSheaf.pullback m.left).obj H).eulerDegree ℂ =
      ((InvertibleSheaf.pullback (a ≫ m).left).obj H).eulerDegree ℂ := by
    rw [← hpair, ← hmk]
    exact hDeg H
  have hFΩ_deg : FΩ.degree ℂ aΩ =
      ((InvertibleSheaf.pullback (a ≫ m).left).obj H).eulerDegree ℂ := by
    rw [TauCeti.AlgebraicGeometry.PrestableMap.degree_def]
    have hmap : FΩ.map ≫ Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
        Limits.pullback.fst V.over.hom (𝟙 Pt) =
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) := by
      dsimp only [FΩ]
      rw [← Category.assoc, TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst]
      exact Category.assoc _ _ _
    have hpb :
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback FΩ.map aΩ =
          TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((InvertibleSheaf.pullback
              (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map ≫
                Limits.pullback.fst V.over.hom (𝟙 Pt))).obj H) := by
      dsimp only [aΩ]
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, hmap]
      exact TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk _ H
    have step1 : ((InvertibleSheaf.pullback
          (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt))).obj H).eulerDegree ℂ =
        ((InvertibleSheaf.pullback (a ≫ m).left).obj H).eulerDegree ℂ := by
      have e1 : ((InvertibleSheaf.pullback
            (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map ≫
              Limits.pullback.fst V.over.hom (𝟙 Pt))).obj H).eulerDegree ℂ =
          HilbertGraph.fiberEulerDegree FΩ.curve.toBase
            (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map ≫
              Limits.pullback.fst V.over.hom (𝟙 Pt)) H ℂ (𝟙 (Spec (.of ℂ))) :=
        (HilbertGraph.fiberEulerDegree_identity (Over.mk FΩ.curve.toBase) _ H).symm
      have e2 : ((InvertibleSheaf.pullback m.left).obj H).eulerDegree ℂ =
          HilbertGraph.fiberEulerDegree F0.curve.toBase m.left H ℂ (𝟙 (Spec (.of ℂ))) :=
        (HilbertGraph.fiberEulerDegree_identity C m.left H).symm
      have hfib := HilbertGraph.fiberEulerDegree_of_iso_total
        (asIso (Limits.pullback.fst F0.curve.toBase (𝟙 Pt))) F0.curve.toBase m.left H ℂ
        (𝟙 (Spec (.of ℂ)))
      simp only [CategoryTheory.asIso_hom] at hfib
      rw [show Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase = FΩ.curve.toBase from by
        show Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase =
          Limits.pullback.snd F0.curve.toBase (𝟙 Pt)
        rw [Limits.pullback.condition, Category.comp_id]] at hfib
      have hfib' : HilbertGraph.fiberEulerDegree FΩ.curve.toBase
            (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map ≫
              Limits.pullback.fst V.over.hom (𝟙 Pt)) H ℂ (𝟙 (Spec (.of ℂ))) =
          HilbertGraph.fiberEulerDegree F0.curve.toBase m.left H ℂ (𝟙 (Spec (.of ℂ))) :=
        hfib
      rw [e1, hfib', ← e2]
      exact hDegH
    rw [hpb]
    exact (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ _).trans step1
  have h_comp_sum : ∑ E ∈ s, FΩ.componentDegree ℂ E aΩ =
      ((InvertibleSheaf.pullback (a ≫ m).left).obj H).eulerDegree ℂ :=
    (componentDegreeSumEqTotal ℂ FΩ hDimD hCompletedNew s hs_mem hs_nonempty hs_cover aΩ).trans
      hFΩ_deg
  have h_comp_pos : ∀ E ∈ s, ¬ FΩ.IsContractedComponent (E : Set FΩ.curve.total) →
      1 ≤ FΩ.componentDegree ℂ E aΩ := by
    intro E hE hEnc
    have hEirr := (hs_mem E).mp hE
    let baseΩ : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) := (𝟙 Pt) ≫ (𝟙 Pt)
    let eV : Limits.pullback (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≅
        Limits.pullback V.over.hom baseΩ :=
      Limits.pullbackLeftPullbackSndIso V.over.hom (𝟙 Pt) (𝟙 Pt)
    have heV_snd : eV.hom ≫ Limits.pullback.snd V.over.hom baseΩ =
        Limits.pullback.snd (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) :=
      Limits.pullbackLeftPullbackSndIso_hom_snd V.over.hom (𝟙 Pt) (𝟙 Pt)
    let FΩ' := FΩ.postcomp eV.hom heV_snd
    have hEnc' : ¬ FΩ'.IsContractedComponent (E.1 : Set FΩ'.curve.total) := by
      rwa [TauCeti.AlgebraicGeometry.PrestableMap.isContractedComponent_postcomp_iff]
    have hpos := noncontractedComponentDegreePos N V.over i ℂ baseΩ FΩ' E hEirr
      (hDimD E.1 hEirr) hEnc'
    have hdeg_eq : FΩ'.componentDegree ℂ E
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (Limits.pullback.fst V.over.hom baseΩ ≫ i.left)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2)) =
        FΩ.componentDegree ℂ E aΩ := by
      rw [TauCeti.AlgebraicGeometry.PrestableMap.componentDegree_postcomp]
      congr 1
      dsimp only [aΩ, H]
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
      congr 1
      dsimp only [eV, baseΩ]
      exact (Limits.pullbackLeftPullbackSndIso_hom_fst_assoc V.over.hom (𝟙 Pt) (𝟙 Pt) i.left).trans
        (Category.assoc _ _ _).symm
    rwa [hdeg_eq] at hpos
  have h_comp_zero : ∀ E ∈ s, FΩ.IsContractedComponent (E : Set FΩ.curve.total) →
      FΩ.componentDegree ℂ E aΩ = 0 := fun E _ hE =>
    TauCeti.AlgebraicGeometry.PrestableMap.IsContractedComponent.componentDegree_eq_zero ℂ FΩ hE aΩ
  haveI : IsClosedImmersion a.left := haClosed
  haveI : IsIso (Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) := by infer_instance
  let Z0 : TopologicalSpace.Closeds F0.curve.total := ⟨Set.range a.left, by
    rw [← Set.image_univ]
    exact haClosed.isClosedEmbedding.isClosedMap _ isClosed_univ⟩
  let Ea : TopologicalSpace.Closeds FΩ.curve.total :=
    ⟨(Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) ⁻¹' (Z0 : Set F0.curve.total),
      Z0.isClosed.preimage (Limits.pullback.fst F0.curve.toBase (𝟙 Pt)).continuous⟩
  have hEa_mem : Ea ∈ s := by
    rw [hs_mem]
    have hfemb : Topology.IsOpenEmbedding (Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) :=
      (Stacks.AlgebraicGeometry.isHomeomorph_of_isIso _).isOpenEmbedding
    refine preimage_mem_irreducibleComponents haRange hfemb ?_
    obtain ⟨x, hx⟩ := haRange.1.1
    exact ⟨x, hx, ⟨(asIso (Limits.pullback.fst F0.curve.toBase (𝟙 Pt))).inv x, by simp⟩⟩
  haveI : IsIntegral (P₁).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  haveI : IsReduced (P₁).left := inferInstance
  let ℓ₀ : (P₁).left ⟶ (Scheme.IdealSheafData.vanishingIdeal Z0).subscheme :=
    IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal Z0).subschemeι a.left
      (by simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (Z := Z0) a.left (Set.Subset.refl _))
  haveI : IsIso ℓ₀ :=
    Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal a.left
      (rfl : Set.range a.left = (Z0 : Set F0.curve.total))
  have hℓfac : ℓ₀ ≫ (Scheme.IdealSheafData.vanishingIdeal Z0).subschemeι = a.left :=
    IsClosedImmersion.lift_fac _ _ _
  haveI : IsReduced (Scheme.IdealSheafData.vanishingIdeal Ea).subscheme := inferInstance
  haveI hfstClosed : IsClosedImmersion (Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) :=
    AlgebraicGeometry.IsClosedImmersion.instOfIsIsoScheme _
  haveI : IsClosedImmersion ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
      Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) :=
    @AlgebraicGeometry.IsClosedImmersion.comp _ _ _ _ _ _ hfstClosed
  let ψ : (Scheme.IdealSheafData.vanishingIdeal Ea).subscheme ⟶
      (Scheme.IdealSheafData.vanishingIdeal Z0).subscheme :=
    IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal Z0).subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt))
      (by simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ (by
        intro y hy
        obtain ⟨x, rfl⟩ := hy
        have h1 : (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι x ∈
            Set.range (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι := ⟨x, rfl⟩
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal] at h1
        exact h1))
  have hψfac : ψ ≫ (Scheme.IdealSheafData.vanishingIdeal Z0).subschemeι =
      (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt) :=
    IsClosedImmersion.lift_fac _ _ _
  haveI : IsIso ψ := Scheme.Hom.isIso_lift_subschemeι_vanishingIdeal _ (by
    have hrange : Set.range ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) =
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt) '' (Ea : Set FΩ.curve.total) := by
      rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal,
        ← Scheme.IdealSheafData.range_subschemeι]
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    rw [hrange]
    show Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ''
        ((Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) ⁻¹' (Z0 : Set F0.curve.total)) =
      (Z0 : Set F0.curve.total)
    exact Function.Surjective.image_preimage
      (fun y => ⟨(asIso (Limits.pullback.fst F0.curve.toBase (𝟙 Pt))).inv y, by simp⟩) _)
  have hsubfst'_assoc : ∀ {Y : Scheme} (h : F0.curve.total ⟶ Y),
      ψ ≫ inv ℓ₀ ≫ a.left ≫ h =
        (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
          Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ h := by
    intro Y h
    rw [← hℓfac]
    simp only [Category.assoc, CategoryTheory.IsIso.inv_hom_id_assoc, Category.id_comp]
    rw [← Category.assoc ψ (Scheme.IdealSheafData.vanishingIdeal Z0).subschemeι h, hψfac]
    exact Category.assoc _ _ _
  letI : (Scheme.IdealSheafData.vanishingIdeal Ea).subscheme.Over (Spec (.of ℂ)) :=
    ⟨(Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
      Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase⟩
  have hcomp : FΩ.componentDegree ℂ Ea aΩ =
      ((InvertibleSheaf.pullback ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        FΩ.map ≫ Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
        Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left)).obj
        (standardProjectiveO1 N).2).eulerDegree ℂ := by
    rw [TauCeti.AlgebraicGeometry.PrestableMap.componentDegree_def,
      TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_def,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    congr 1
    show TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.map)
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
          (Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt))
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk H)) =
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.map ≫
          Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
          Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2)
    rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
      show TauCeti.AlgebraicGeometry.LineBundleClass.mk H =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback i.left
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2) from
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk i.left _).symm,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp]
    simp only [Category.assoc]
    show (⟨(Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.curve.toBase⟩ :
        (Scheme.IdealSheafData.vanishingIdeal Ea).subscheme.Over (Spec (.of ℂ))) =
      ⟨(Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase⟩
    congr 1
    show (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        Limits.pullback.snd F0.curve.toBase (𝟙 Pt) =
      (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
        Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase
    exact ((congrArg ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ ·)
      (Category.comp_id _)).symm).trans
        (congrArg ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ ·)
          Limits.pullback.condition.symm)
  have h_deg_a : FΩ.componentDegree ℂ Ea aΩ =
      ((InvertibleSheaf.pullback (a ≫ m).left).obj H).eulerDegree ℂ := by
    rw [hcomp]
    have stepA : ((InvertibleSheaf.pullback
          ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.map ≫
            Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left)).obj
          (standardProjectiveO1 N).2).eulerDegree ℂ =
        HilbertGraph.fiberEulerDegree
          ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
            Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase)
          ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.map ≫
            Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left)
          (standardProjectiveO1 N).2 ℂ (𝟙 (Spec (.of ℂ))) :=
      (HilbertGraph.fiberEulerDegree_identity
        (Over.mk ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
          Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase)) _ _).symm
    rw [stepA]
    have e1 : (ψ ≫ inv ℓ₀) ≫ (P₁).hom =
        (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
          Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase := by
      rw [← a.w]
      show (ψ ≫ inv ℓ₀) ≫ (a.left ≫ F0.curve.toBase) =
        (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
          Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.curve.toBase
      simp only [Category.assoc]
      exact hsubfst'_assoc F0.curve.toBase
    have e2 : (ψ ≫ inv ℓ₀) ≫ (a.left ≫ m.left ≫ i.left) =
        (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.map ≫
          Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
          Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left := by
      have hpf : FΩ.map ≫ Limits.pullback.fst
            (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) =
          Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map :=
        TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst F0 (𝟙 Pt)
      calc (ψ ≫ inv ℓ₀) ≫ (a.left ≫ m.left ≫ i.left)
          = ψ ≫ inv ℓ₀ ≫ a.left ≫ m.left ≫ i.left := Category.assoc _ _ _
        _ = (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
              Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ m.left ≫ i.left :=
            hsubfst'_assoc _
        _ = (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
              ((Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map) ≫
                Limits.pullback.fst V.over.hom (𝟙 Pt)) ≫ i.left :=
            congrArg ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ i.left) (Category.assoc _ _ _).symm))
        _ = (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫
              (FΩ.map ≫ Limits.pullback.fst
                (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt)) ≫
                Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left :=
            congrArg ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ ·)
              (congrArg (· ≫ i.left)
                (congrArg (· ≫ Limits.pullback.fst V.over.hom (𝟙 Pt)) hpf.symm))
        _ = (Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ FΩ.map ≫
              Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
              Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ i.left :=
            congrArg ((Scheme.IdealSheafData.vanishingIdeal Ea).subschemeι ≫ ·)
              ((Category.assoc (FΩ.map ≫ Limits.pullback.fst
                  (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt))
                (Limits.pullback.fst V.over.hom (𝟙 Pt)) i.left).trans
                (Category.assoc _ _ _))
    have hfib := HilbertGraph.fiberEulerDegree_of_iso_total (asIso (ψ ≫ inv ℓ₀))
      (P₁).hom (a.left ≫ m.left ≫ i.left) (standardProjectiveO1 N).2 ℂ (𝟙 (Spec (.of ℂ)))
    simp only [CategoryTheory.asIso_hom] at hfib
    rw [e1, e2] at hfib
    rw [hfib, HilbertGraph.fiberEulerDegree_identity P₁ (a.left ≫ m.left ≫ i.left)
      (standardProjectiveO1 N).2]
    have hHdef : H = (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2 := rfl
    rw [hHdef]
    show ((InvertibleSheaf.pullback (a.left ≫ m.left ≫ i.left)).obj
        (standardProjectiveO1 N).2).eulerDegree ℂ =
      ((InvertibleSheaf.pullback (a.left ≫ m.left)).obj
        ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)).eulerDegree ℂ
    rw [eulerDegree_pullback_comp]
    simp only [Category.assoc]
  have h_unique : ∀ E ∈ s, E ≠ Ea → FΩ.IsContractedComponent (E : Set FΩ.curve.total) := by
    intro E hEs hne
    by_contra hEnc
    have hnonneg : ∀ E' ∈ s, 0 ≤ FΩ.componentDegree ℂ E' aΩ := by
      intro E' hE'
      by_cases hc : FΩ.IsContractedComponent (E' : Set FΩ.curve.total)
      · rw [h_comp_zero E' hE' hc]
      · have hpos' := h_comp_pos E' hE' hc; linarith
    have hEpos := h_comp_pos E hEs hEnc
    have hsum1 : ∑ E' ∈ s, FΩ.componentDegree ℂ E' aΩ =
        FΩ.componentDegree ℂ Ea aΩ + ∑ E' ∈ s.erase Ea, FΩ.componentDegree ℂ E' aΩ :=
      (Finset.add_sum_erase s _ hEa_mem).symm
    have hE_erase : E ∈ s.erase Ea := Finset.mem_erase.mpr ⟨hne, hEs⟩
    have hsum2 : ∑ E' ∈ s.erase Ea, FΩ.componentDegree ℂ E' aΩ =
        FΩ.componentDegree ℂ E aΩ +
          ∑ E' ∈ (s.erase Ea).erase E, FΩ.componentDegree ℂ E' aΩ :=
      (Finset.add_sum_erase (s.erase Ea) _ hE_erase).symm
    have hrest : 0 ≤ ∑ E' ∈ (s.erase Ea).erase E, FΩ.componentDegree ℂ E' aΩ :=
      Finset.sum_nonneg fun E' hE' =>
        hnonneg E' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hE'))
    linarith
  have h_card_lt : s.card < 2 := by
    by_contra hcard
    have hcard2 : 2 ≤ s.card := Nat.le_of_not_lt hcard
    let _ : Algebra ℂ ℂ :=
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ ((𝟙 Pt) ≫ (𝟙 Pt)).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom).toAlgebra
    have : ConnectedSpace FΩ.curve.total :=
      AlgebraicGeometry.GeometricallyConnected.connectedSpace_of_subsingleton
        (f := FΩ.curve.toBase)
    obtain ⟨E₁, _, hE₁c, hE₁m⟩ :=
      reducibleGenusZeroTwoMarks ℂ FΩ hDimD hCompletedD (hGenusZero ℂ (𝟙 Pt))
        (fun E hE => (isStableMap_iff_of_genusZero F0 hGenusZero).mp hStab ℂ (𝟙 Pt) E hE)
        s hs_mem Ea hEa_mem h_unique hcard2
    obtain ⟨σ, -, hσ_eq⟩ :=
      (FΩ.isContractedComponent_iff_exists_subschemeι_comp_eq_section
        (E := E₁) hE₁c.mem_irreducibleComponents).mp hE₁c
    have hmark : ∀ j : Fin 2,
        FΩ.curve.marking j ≫ (FΩ.map ≫
          Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
          Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) =
        σ ≫ (Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
          Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) := by
      intro j
      have hℓjrange : Set.range (FΩ.curve.marking j) ⊆ (E₁ : Set FΩ.curve.total) := by
        rw [Set.range_subset_iff]
        intro x
        have hx : x = default := Subsingleton.elim _ _
        subst hx
        exact hE₁m j
      let ℓj : Pt ⟶ (Scheme.IdealSheafData.vanishingIdeal E₁).subscheme :=
        IsClosedImmersion.lift (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι
          (FΩ.curve.marking j)
          (by simpa using Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (FΩ.curve.marking j) hℓjrange)
      have hℓj : ℓj ≫ (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι =
          FΩ.curve.marking j := IsClosedImmersion.lift_fac _ _ _
      have hℓjbase : ℓj ≫ (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι ≫
          FΩ.curve.toBase = 𝟙 Pt := by
        rw [← Category.assoc, hℓj]
        exact TauCeti.AlgebraicGeometry.PointedPrestableFamily.marking_comp_toBase FΩ.curve j
      have hstep : FΩ.curve.marking j ≫ (FΩ.map ≫
            Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) =
          (ℓj ≫ (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι ≫ FΩ.curve.toBase) ≫
            σ ≫ (Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
              Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) := by
        rw [← hℓj]
        simp only [Category.assoc]
        rw [← Category.assoc (Scheme.IdealSheafData.vanishingIdeal E₁).subschemeι FΩ.map
          (Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left), hσ_eq]
        simp only [Category.assoc]
      rw [hstep, hℓjbase]
      exact Category.id_comp _
    have hev : ∀ j : Fin 2, evAt[V, f, j] ≫ π.left =
        σ ≫ (Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
          Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) := by
      intro j
      have hm' : FΩ.curve.marking j ≫ Limits.pullback.fst F0.curve.toBase (𝟙 Pt) =
          F0.curve.marking j := by
        have hm := TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullback_marking_fst
          F0.curve (𝟙 Pt) j
        rwa [Category.id_comp] at hm
      have h1 : FΩ.curve.marking j ≫ (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫
            F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) =
          evAt[V, f, j] ≫ π.left := by
        calc FΩ.curve.marking j ≫ (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫
              F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left)
            = (FΩ.curve.marking j ≫ Limits.pullback.fst F0.curve.toBase (𝟙 Pt)) ≫
              (F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) :=
            (Category.assoc _ _ _).symm
          _ = F0.curve.marking j ≫ (F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) ≫
              π.left) := by rw [hm']
          _ = F0.ev j ≫ (Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) :=
            TauCeti.AlgebraicGeometry.PrestableMap.marking_comp_map_assoc F0 j _
          _ = evAt[V, f, j] ≫ π.left := (Category.assoc _ _ _).symm
      have h2 : FΩ.curve.marking j ≫ (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫
            F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) =
          FΩ.curve.marking j ≫ (FΩ.map ≫
            Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
            Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) := by
        have hpf : FΩ.map ≫ Limits.pullback.fst
            (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) =
          Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫ F0.map :=
        TauCeti.AlgebraicGeometry.PrestableMap.pullback_map_fst F0 (𝟙 Pt)
        calc FΩ.curve.marking j ≫ (Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫
              F0.map ≫ Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left)
            = FΩ.curve.marking j ≫ ((Limits.pullback.fst F0.curve.toBase (𝟙 Pt) ≫
                F0.map) ≫ (Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left)) :=
              congrArg (FΩ.curve.marking j ≫ ·) (Category.assoc _ _ _).symm
          _ = FΩ.curve.marking j ≫ ((FΩ.map ≫ Limits.pullback.fst
                (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt)) ≫
                (Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left)) :=
              congrArg (FΩ.curve.marking j ≫ ·)
                (congrArg (· ≫ (Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left)) hpf.symm)
          _ = FΩ.curve.marking j ≫ (FΩ.map ≫
                Limits.pullback.fst (Limits.pullback.snd V.over.hom (𝟙 Pt)) (𝟙 Pt) ≫
                Limits.pullback.fst V.over.hom (𝟙 Pt) ≫ π.left) :=
              congrArg (FΩ.curve.marking j ≫ ·) (Category.assoc _ _ _)
      rw [← h1, h2]
      exact hmark j
    exact haMarks ((hev 0).trans (hev 1).symm)
  have h_card_eq : s.card = 1 := by
    have hpos : 0 < s.card := Finset.Nonempty.card_pos hs_nonempty
    omega
  obtain ⟨E, hE_eq⟩ := Finset.card_eq_one.mp h_card_eq
  have hE_mem : E ∈ s := by rw [hE_eq]; exact Finset.mem_singleton_self E
  have hE_top : E = ⊤ := by
    have hcov := hs_cover
    rw [hE_eq, Finset.sup_singleton, id_eq] at hcov
    exact hcov
  have hE_irr : IsIrreducible (Set.univ : Set FΩ.curve.total) := by
    have h := ((hs_mem E).mp hE_mem).1
    rwa [hE_top] at h
  haveI : IrreducibleSpace FΩ.curve.total :=
    @IrreducibleSpace.mk _ _ ⟨hE_irr.2⟩ ⟨hE_irr.1.some⟩
  haveI : IrreducibleSpace (↥(Limits.pullback F0.curve.toBase (𝟙 Pt) : AlgebraicGeometry.Scheme)) :=
    inferInstanceAs (IrreducibleSpace FΩ.curve.total)
  haveI : IrreducibleSpace F0.curve.total :=
    Function.Surjective.irreducibleSpace
      (Limits.pullback.fst F0.curve.toBase (𝟙 Pt)).continuous
      (fun y => ⟨(asIso (Limits.pullback.fst F0.curve.toBase (𝟙 Pt))).inv y, by simp⟩)
  haveI : IrreducibleSpace C.left := inferInstanceAs (IrreducibleSpace F0.curve.total)
  have hrange_univ : Set.range a.left = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _)
      (haRange.2 (IrreducibleSpace.isIrreducible_univ _) (Set.subset_univ _))
  haveI : IsReduced F0.curve.total := by
    haveI : IsReduced FΩ.curve.total := hRedD
    haveI : IsReduced (Limits.pullback F0.curve.toBase (𝟙 Pt) : AlgebraicGeometry.Scheme) :=
      inferInstanceAs (IsReduced FΩ.curve.total)
    exact isReduced_of_isOpenImmersion
      (asIso (Limits.pullback.fst F0.curve.toBase (𝟙 Pt))).inv
  haveI : IsReduced C.left := inferInstanceAs (IsReduced F0.curve.total)
  haveI : AlgebraicGeometry.Surjective a.left := ⟨Set.range_eq_univ.mp hrange_univ⟩
  haveI : IsIso a.left := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective a.left
  haveI : IsIso ((Over.forget (Spec (.of ℂ))).map a) := inferInstanceAs (IsIso a.left)
  exact isIso_of_reflects_iso a (Over.forget (Spec (.of ℂ)))

end HodgeAtoms
