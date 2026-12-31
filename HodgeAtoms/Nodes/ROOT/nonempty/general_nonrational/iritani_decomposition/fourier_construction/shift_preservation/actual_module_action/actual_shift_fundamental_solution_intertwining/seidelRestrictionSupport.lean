module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.forward_section_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.inverse_section_comparison

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.two_torus_end_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.finite_support
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import HodgeAtoms.Nodes.change.localized_fixed_borel_integral
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.euler_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import Hironaka.Scheme.BlowUpSequence.SmoothCenter

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidelSupportNative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.bulk_support
import HodgeAtoms.Nodes.def.iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public noncomputable section
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Manifold ContDiff


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj BigOperators TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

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
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "A" => HomogeneousParameterLocalization ℂ

attribute [local instance] Classical.propDecidable

set_option linter.style.haveILetI false
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ
local notation "P" => MvPolynomial Bool ℂ

local notation "Space(" V ")" => (Over.post AlgSpace.ofScheme).obj V
local notation "An(" V ")" => complexAlgebraicSpaceRealization.obj (Space(V))

local notation "Pt" => Spec (CommRingCat.of ℂ)

/-- For a homogeneous constant insertion, each bulk coefficient of the fundamental solution admits rational fixed-component representatives after localization. Each representative is supported on a compact subset of the marked incidence locus of its numerical degree, with degree zero allowing the entire component. -/
theorem seidelRestrictionSupport :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    let label : Fin 3 → MasterFixedComponent := ![.X, .Z, .Xt]
    let exp (m : BulkMonomial[degree]) := bulkIndexExponent (d := degree) m
    let V (j : Fin 3) := (seidelMasterComponent g (label j)).1
    let inc (j : Fin 3) := (seidelMasterComponent g (label j)).2
    let points (v : Over Pt) := (complexAlgebraicSpaceSchemeMap v (𝟙 (Space(v)))).hom
    let cmp (v : Over Pt) := IsHomeomorph.homeomorph (points v) (isHomeomorph_complexAlgebraicSpaceSchemeMap_id v)
    let native (j : Fin 3) {Z : Over Pt} (h : V j = Z)
        (c : A ⊗[ℚ] OrdinaryCohomologyRing (An(V j)) ℚ) :=
      letI : MulAction ℂˣ (ComplexPoint Z) := Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
      letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
      let f := (points (V j)).comp (Point.continuousMap (eqToHom h.symm))
      complexifyFixedBorelCoefficients (ComplexPoint Z) (fun _ _ => rfl)
        ((ordinaryCohomologyPullback ℚ f).toLinearMap.baseChange A c)
    let res := masterBorelRestrictionHom X.over I g
    let KM (p : loop[X, I]) (q : D[X, I]) (m : BulkMonomial[degree]) :=
      equivariantFundamentalSolutionCoefficient W[X, I] (masterTarget_action_coordinates g)
        degree bulk hbulk q (exp m) (borelLoopToRational F[X, I] p)
    letI : LocallyOfFiniteType (Over.mk (𝟙 Pt)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    let through (d : D[X, I]) (x : Pt ⟶ (W[X, I]).scheme) :=
      d = 0 ∨ ∃ (n : ℕ) (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 F[X, I])
        (f : Stack.GenusZeroStableMap (W[X, I]).over n c (Over.mk (𝟙 Pt))) (i : Fin n),
        QuotientAddGroup.mk (markedMapPointImageCycle (W[X, I]).structureMap
          f.toStableMap.obj) = d.val ∧
        f.toStableMap.obj.of.obj.ev i ≫ Limits.pullback.fst (W[X, I]).structureMap (𝟙 Pt) = x
    ∀ (a : BorelCohomologyRing F[X, I] ℂ) (na : ℕ), (∀ j, j ≠ na → a j = 0) →
      ∀ (m : BulkMonomial[degree]) (d : D[X, I]),
      let x := KM (Polynomial.C a) d m
      ∃ u : ∀ j, A ⊗[ℚ] OrdinaryCohomologyRing (An(V j)) ℚ,
        (native 0 (seidelMasterComponent_scheme g .X) (u 0) = (res x).1 ∧
         native 1 (seidelMasterComponent_scheme g .Z) (u 1) = (res x).2.1 ∧
         native 2 (seidelMasterComponent_scheme g .Xt) (u 2) = (res x).2.2) ∧
        ∀ j, ∃ K : Set (An(V j)), IsCompact K ∧
          (∀ z ∈ K, through d ((cmp (V j)).symm z ≫ inc j).left) ∧
          ∀ U : Set (An(V j)), IsOpen U → Disjoint (closure U) K →
            (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap.baseChange A (u j) = 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  letI : LocallyOfFiniteType (Over.mk (𝟙 Pt)).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  intro label exp V inc points cmp native res KM through a na ha m d x
  classical
  obtain ⟨pres⟩ := (inferInstance : IsProjective X.structureMap).nonempty_presentation
  have hPimm := pres.isClosedImmersion
  let PZ : ProjectiveSpace.Presentation (I.subschemeι ≫ X.over.hom) := {
    ambientDimension := pres.ambientDimension
    immersion := I.subschemeι ≫ pres.immersion
    immersion_toBase := by
      show (I.subschemeι ≫ pres.immersion) ≫
        ProjectiveSpace.toBase (Fin (pres.ambientDimension + 1)) (Spec ↧ℂ) =
        I.subschemeι ≫ X.structureMap
      rw [Category.assoc, pres.immersion_toBase] }
  have : IsProjective (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    (blowup_projectivity (X := X.over) I).2
  have : IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom := ⟨⟨PZ⟩⟩
  have : Smooth (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    ‹Smooth (I.subschemeι ≫ X.over.hom)›
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hBl : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme)
      (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.scheme) I
  have : Smooth (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    SmoothOfRelativeDimension.smooth (TopologicalSpace.dim X.scheme) _
  have hfinCP : ∀ (V : Over Pt) [IsProper V.hom] [IsProjective V.hom] [Smooth V.hom] (q : ℕ),
      Module.Finite ℚ
        (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint V)) q : Type) := by
    intro V hP hP2 hSm q
    have hfin' := finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ V q
    have hfinQ : Module.Finite ℚ (Homology ℚ (TopCat.of (ComplexPoint V)) q) := hfin'
    have := hfinQ
    have := (Module.finite_dual_iff (K := ℚ)
      (V := Homology ℚ (TopCat.of (ComplexPoint V)) q)).mpr hfinQ
    exact Module.Finite.equiv
      (cohomologyEquivDualHomology ℚ (TopCat.of (ComplexPoint V)) q).symm
  have hsurjX := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.X).1)
    X.over (seidelMasterComponent_scheme g .X) (fun _ _ => rfl) (hfinCP X.over)
  have hsurjZ := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.Z).1)
    (Over.mk (I.subschemeι ≫ X.over.hom)) (seidelMasterComponent_scheme g .Z)
    (fun _ _ => rfl) (hfinCP (Over.mk (I.subschemeι ≫ X.over.hom)))
  have hsurjXt := nativeMap_surjective ((seidelMasterComponent g MasterFixedComponent.Xt).1)
    (Over.mk (I.blowUpπ ≫ X.over.hom)) (seidelMasterComponent_scheme g .Xt)
    (fun _ _ => rfl) (hfinCP (Over.mk (I.blowUpπ ≫ X.over.hom)))
  obtain ⟨e0, he0⟩ := hsurjX (res x).1
  obtain ⟨e1, he1⟩ := hsurjZ (res x).2.1
  obtain ⟨e2, he2⟩ := hsurjXt (res x).2.2
  let allowed (y : F[X, I]) := through d y.left
  have hs : (∀ y, allowed y) ∨
      ∃ (K : Set F[X, I]) (v : ℤ → BorelCohomologyRing F[X, I] ℂ), IsCompact K ∧
        (∀ y ∈ K, allowed y) ∧ BorelLoopExpansionAtInfinity F[X, I] ℂ x v ∧
        ∀ (U : Type) [TopologicalSpace U] [MulAction ℂˣ U] [ContinuousSMul ℂˣ U]
          (f : C(U,F[X, I])) (hf : ∀ (t : ℂˣ) (u : U), f (t • u) = t • f u),
          (∀ (t : ℂˣ) (u : U), t • f u = f u) → (∀ u, f u ∉ K) →
          ∀ j, borelCohomologyRingPullback (R := ℂ) f hf (v j) = 0 := by
    by_cases hd : d = 0
    · exact Or.inl (fun _ => Or.inl hd)
    obtain ⟨K, v, hK, hits, hv, vanish⟩ := geometricBorel_bulk_support W[X, I]
      (masterTarget_action_coordinates g) degree bulk hbulk d (exp m) hd a na ha
    refine Or.inr ⟨K, v, hK, ?_, hv, vanish⟩
    intro y hy
    obtain ⟨n, β, M, i, hβ, hi⟩ := hits y hy
    refine Or.inr ⟨n, β, M, i, hβ, ?_⟩
    have he := congrArg Over.Hom.left hi
    rw [← PrestableMap.marking_comp_map]
    exact (Category.assoc (M.toStableMap.obj.of.obj.curve.marking i) M.toStableMap.obj.of.obj.map
      (Limits.pullback.fst (W[X,I]).structureMap (𝟙 Pt))).trans
      ((markedMapMark_left n i M.toStableMap.obj).symm.trans he)
  letI : IsProjective (W[X, I]).over.hom :=
    inferInstanceAs (IsProjective (W[X, I]).structureMap)
  letI : IsSeparated (W[X, I]).over.hom := inferInstance
  letI : T2Space (Point ℂ (masterBlowup X.over I)) := inferInstanceAs (T2Space F[X,I])
  letI : MulAction ℂˣ (Point ℂ (masterBlowup X.over I)) := masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (Point ℂ (masterBlowup X.over I)) := masterTarget_continuousSMul g
  have transport (Z : Over Pt) [IsProjective Z.hom]
      [MulAction ℂˣ (ComplexPoint Z)] [ContinuousSMul ℂˣ (ComplexPoint Z)]
      (hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z), t • z = z)
      (b : Z ⟶ masterBlowup X.over I)
      (hb : ∀ (t : ℂˣ) (z : ComplexPoint Z),
        Point.continuousMap b (t • z) = t • Point.continuousMap b z)
      (D : Over Pt) (i : D ⟶ masterBlowup X.over I) (h : D = Z)
      (he : (⟨D, i⟩ : Σ U : Over Pt, U ⟶ masterBlowup X.over I) = ⟨Z, b⟩)
      (u : A ⊗[ℚ] OrdinaryCohomologyRing (An(D)) ℚ)
      (hu : complexifyFixedBorelCoefficients (ComplexPoint Z) hZ
        ((ordinaryCohomologyPullback ℚ ((points D).comp
          (Point.continuousMap (eqToHom h.symm)))).toLinearMap.baseChange A u) =
        localizedBorelPullback (R := ℂ) (Point.continuousMap b) hb x) :
      ∃ K : Set (An(D)), IsCompact K ∧
        (∀ z ∈ K, through d ((cmp D).symm z ≫ i).left) ∧
        ∀ U : Set (An(D)), IsOpen U → Disjoint (closure U) K →
          (ordinaryCohomologyPullback ℚ (ContinuousMap.subtypeVal U)).toLinearMap.baseChange A u = 0 := by
    subst D
    have hi : i = b := eq_of_heq (Sigma.mk.inj he).2
    subst i
    have hf : (points Z).comp (Point.continuousMap (eqToHom (rfl : Z = Z))) =
        (cmp Z).toContinuousMap := by
      apply ContinuousMap.ext
      intro z
      change points Z (z ≫ eqToHom (rfl : Z = Z)) = points Z z
      rw [eqToHom_refl, Category.comp_id]
    rw [hf] at hu
    exact seidelSupportNative hZ (cmp Z) (Point.continuousMap b) hb u x hu allowed hs
  refine ⟨fun j => match j with | 0 => e0 | 1 => e1 | 2 => e2, ⟨he0, he1, he2⟩, ?_⟩
  have hr := masterBorelRestrictionHom_apply X.over I g x
  change res x = _ at hr
  rw [hr] at he0 he1 he2
  intro j
  fin_cases j
  · exact transport X.over (fun _ _ => rfl) g.infinityComponent
      (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl) (iF := g.infinityComponent) (by simp))
      (V 0) (inc 0) (seidelMasterComponent_scheme g .X) (seidelMasterComponent_eq g .X) e0 he0
  · exact transport Zc[X.over,I] (fun _ _ => rfl) g.centerComponent
      (masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp))
      (V 1) (inc 1) (seidelMasterComponent_scheme g .Z) (seidelMasterComponent_eq g .Z) e1 he1
  · exact transport Blc[X.over,I] (fun _ _ => rfl) g.special
      (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl) (iF := g.special) (by simp))
      (V 2) (inc 2) (seidelMasterComponent_scheme g .Xt) (seidelMasterComponent_eq g .Xt) e2 he2

end HodgeAtoms
