module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.star_weight
public import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_vertical_mixed_chow
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_ordinary_power.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

import HodgeAtoms.Nodes.def.chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize

public section
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

set_option backward.isDefEq.respectTransparency false in
theorem geometricBorelStage_verticalCycles
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (s : ℕ) (_hs : 2 ≤ s) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
    let p₀ := a₀.pair
    letI := p₀.action
    letI := p₀.torsorObject.act
    ∀ (Yb : Over p₀.quotient.left)
      (eB : ComplexPoint p₀.quotient ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map p₀.quotient.hom).obj Yb) ≃ₜ
        borelApproximation (ComplexPoint W.over) s)
      (coordinates : ComplexPoint p₀.torsorObject.E ≃ₜ
        Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (labels : ULift.{0} (Fin p₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (cover : p₀.torsorObject.E ⊗ W.over ⟶ (Over.map p₀.quotient.hom).obj Yb),
      (∀ (u : ComplexPoint p₀.torsorObject.E) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ p₀.openTorsor.eps).left.appTop
            (AffineSpace.coord (Spec (CommRingCat.of ℂ)) (labels.symm (⟨0⟩, ⟨j⟩))))) →
      BorelAssociatedBundleChart s p₀.torsorObject.E W.over p₀.quotient Yb
        p₀.torsorObject.π cover coordinates eB eY →
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := p₀.torsorObject.E))
        (ModObj.smul (M := (T).X) (X := W.over))
        p₀.torsorObject.π Yb cover →
      ∀ [IsIntegral ((Over.map p₀.quotient.hom).obj Yb).left]
        [IsProjective ((Over.map p₀.quotient.hom).obj Yb).hom]
        [SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          ((Over.map p₀.quotient.hom).obj Yb).hom],
      let V : SmoothProjectiveComplexVariety :=
        { scheme := ((Over.map p₀.quotient.hom).obj Yb).left
          structureMap := ((Over.map p₀.quotient.hom).obj Yb).hom
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      let p := fun w : ComplexPoint p₀.torsorObject.E => (Over.homMk (W.over.hom ≫ w.left) (by
        rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ p₀.torsorObject.E)
      let j : ComplexPoint p₀.torsorObject.E → (W.over ⟶ V.over) := fun w => lift (p w) (𝟙 W.over) ≫ cover
      ∀ (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses V.structureMap),
        Function.Injective ι →
        (∀ w : ComplexPoint p₀.torsorObject.E,
          IsPullback (j w).left W.structureMap Yb.hom (w ≫ p₀.torsorObject.π).left ∧
          ∃ hcl : IsClosedImmersion (j w).left,
            @numericalInclusionPushforward W V (j w).left hcl (j w).w = ι) →
        ∀ (d : effectiveNumericalCurveClasses W.structureMap) (k : ℕ)
          (xs : List (BorelCohomologyRing (ComplexPoint W.over) ℂ))
          (y : BorelCohomologyRing (ComplexPoint W.over) ℂ),
          let marks := xs ++ [y]
          ¬ (d = 0 ∧ marks.length < 3) →
          ∀ st : FiniteBorelDescendantStage (representedStableMapNumericalFiber W d)
            marks.length s (2*s) (borelApproximation (ComplexPoint W.over) s)
              (borelApproximation PUnit s),
          (∀ z : representedStableMapNumericalFiber W d,
            IsGeometricStableMapBorelStage W marks.length z.val.2 s
              (st.reindex (fun _ : PUnit.{1} => z))) →
          let powers : Fin marks.length → ℕ := fun i => if i.val = xs.length then k else 0
          let r := fun x => (stageCappedCycle st x powers).1
          let Z := TopCat.of (ComplexPoint (schemePower V.over marks.length))
          let eV : TopCat.of (ComplexPoint V.over) ⟶ borelApproximation (ComplexPoint W.over) s :=
            TopCat.ofHom eY.toContinuousMap
          ∃ f : representedStableMapNumericalFiber W d →
              (TopCat.of (ComplexPoint st.P) ⟶ Z),
              (∀ x i, (f x ≫ Stack.schemePowerProjTop V.over marks.length i) ≫ eV = st.pr i) ∧
              (∑ β ∈ (representedStableMapHomologyClasses_finite V (ι d)).toFinset,
                if h : 0 ≤ descendantCycleDim V marks.length powers β then
                  DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j))
                    (2 * (descendantCycleDim V marks.length powers β).toNat)
                    (descendantCycleClass V marks.length powers β _ (Int.toNat_of_nonneg h).symm)
                else 0) =
              (∑ x : representedStableMapNumericalFiber W d, if h : 0 ≤ r x then
                DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j)) (2 * (r x).toNat)
                  (homologyMap ℚ _ (f x) (stageEvaluationCycle st x powers _
                    (Int.toNat_of_nonneg h).symm))
                else 0) := by
  intro a₀ p₀
  let := p₀.action
  let := p₀.torsorObject.act
  intro Yb eB eY coordinates labels cover hcoord chart ha hInt hProj hSm
  intro V p j ι hinj hι d k xs y marks _stable st hst powers r Z eV
  have : IsProper V.over.hom := inferInstanceAs (IsProper V.structureMap)
  let B := p₀.quotient
  have : IsIntegral B.left := mkStandardStablePair_quotient_isIntegral 1 0 (s+1) (by omega)
  have : IsProjective B.hom := mkStandardStablePair_quotient_isProjective 1 1 0 (s+1) (by omega)
  have hb : SmoothOfRelativeDimension s B.hom := by
    have h := pair_quotient_smoothOfRelativeDimension 1 (k := ℂ) a₀
    have hd : a₀.pair.dimension = s+1 := mkStandardStablePair_rankOne_dimension 1 0 s _
    rw [hd, Nat.add_sub_cancel] at h
    exact h
  have : Smooth B.hom := hb.smooth
  have := SmoothOfRelativeDimension.of_isIntegral W.over.hom
  have : Smooth (T).X.hom := splitTorus_smooth 1
  have : IsIntegral Yb.left := hInt
  have : IsProjective (Yb.hom ≫ B.hom) := hProj
  have : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
      (Yb.hom ≫ B.hom) := hSm
  let P := p₀.torsorObject
  have : Smooth P.π.left := @fppfTorsor_smooth _ (T).X B P.E _ P.act P.π P.isTorsor _
  have : Surjective P.π.left := P.isTorsor.isSurjective
  let v : ComplexPoint P.E := coordinates.symm ⟨fun _ => (1 : ℂ), by
    intro hzero
    exact one_ne_zero (congrFun hzero ⟨0, Nat.succ_pos s⟩)⟩
  obtain ⟨w,hw⟩ := verticalFibreDimension W (TopologicalSpace.dim W.over.left) s ha v
  obtain ⟨pb,cl,hn⟩ := hι w
  have hnum (a : effectiveNumericalCurveClasses W.structureMap) :
      properNumericalCurvePushforward (j w).left (j w).w a.val = (ι a).val := by
    rw [← hn]
    exact (BlowupCoefficientRings.numericalInclusionPushforward_coe
      (Z := W) (Y := V) (j w).left (j w).w a).symm
  let L := fun β : IntegralSingularHomology 2 (ComplexPoint V.over) =>
    if h : 0 ≤ descendantCycleDim V marks.length powers β then
      DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j))
        (2 * (descendantCycleDim V marks.length powers β).toNat)
        (descendantCycleClass V marks.length powers β _ (Int.toNat_of_nonneg h).symm)
    else 0
  let D := fun (x : representedStableMapNumericalFiber W d)
      (f : TopCat.of (ComplexPoint st.P) ⟶ Z) =>
    if h : 0 ≤ r x then
      DirectSum.lof ℚ ℕ (fun j => ↥(Homology ℚ Z j)) (2 * (r x).toNat)
        (homologyMap ℚ _ f (stageEvaluationCycle st x powers _ (Int.toNat_of_nonneg h).symm))
    else 0
  refine verticalFiberAssembly W V (j w) d (ι d) (hnum d)
    (fun f => ∀ i, (f ≫ schemePowerProjTop V.over marks.length i) ≫ eV = st.pr i) L D ?_
  intro β hβ
  let B' : SmoothProjectiveComplexVariety :=
    { scheme := B.left, structureMap := B.hom, smooth := hb.smooth }
  let q : V.over ⟶ B'.over := Over.homMk Yb.hom rfl
  have hcompq : IsProper (q.left ≫ B'.structureMap) := by
    rw [show q.left ≫ B'.structureMap = V.structureMap from q.w]
    infer_instance
  have : IsProper q.left := IsProper.of_comp (f := q.left) (g := B'.structureMap)
  let u := (w ≫ P.π).left
  have hu : u ≫ B'.structureMap = 𝟙 _ := (w ≫ P.π).w
  have : IsProper (u ≫ B'.structureMap) := by rw [hu]; infer_instance
  have : IsProper u := IsProper.of_comp (f := u) (g := B'.structureMap)
  obtain ⟨A,hA⟩ : ∃ A : TauCeti.AlgebraicGeometry.InvertibleSheaf B'.scheme,
      IsAmple B'.scheme A := by
    let _ : B'.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨B'.structureMap⟩
    have : IsGrothendieckProjective (B'.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      smoothProjectiveComplexVariety_isGrothendieckProjective B'
    exact projectiveHasAmpleInvertibleSheaf ℂ B'.scheme
  have hzero := numericalFibre_projection_zero (W := W) (V := V) (B := B') (j w) q u hu pb.w d
  rw [hn] at hzero
  have hz := contracted_stable_map_integral_pushforward_zero V B' q q.w A hA (ι d) hzero hβ
  let I := {b : IntegralSingularHomology 2 (ComplexPoint W.over) //
    b ∈ representedStableMapHomologyClasses W.over d ∧
    β = IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map (j w)) b}
  let x := fun b : I => (⟨(d,b.val),
    (mem_representedStableMapNumericalFiber W d _).mpr ⟨b.property.1,rfl⟩⟩ :
      representedStableMapNumericalFiber W d)
  have : Finite (representedStableMapHomologyClasses W.over d) :=
    (representedStableMapHomologyClasses_finite W d).to_subtype
  have fin : Finite I := Finite.of_injective
    (fun i : I => (⟨i.val,i.property.1⟩ : representedStableMapHomologyClasses W.over d))
    (fun _ _ eq => Subtype.ext (congrArg (fun z : representedStableMapHomologyClasses W.over d => z.val) eq))
  let inst : Fintype I := Fintype.ofFinite I
  have hd (i : I) : st.v (x i) + s = gwVirtualDimension V marks.length β := by
    have eq := (hst (x i)).v_eq PUnit.unit
    rw [FiniteBorelDescendantStage.reindex_v] at eq
    rw [eq, i.property.2]
    exact (hw marks.length i.val).symm
  have maps (i : I) : ∃ f : st.P ⟶ schemePower V.over marks.length,
      ∀ l, (complexAnalytification.map f ≫ schemePowerProjTop V.over marks.length l) ≫ eV = st.pr l :=
    verticalStagePower st (x i) V eY
      (verticalOrdinaryPower W marks.length i.val s _ (hst (x i))
        Yb eB eY coordinates labels cover hcoord chart ha)
  choose f hf using maps
  refine ⟨inst, fun i => complexAnalytification.map (f i), hf, ?_⟩
  obtain ⟨g,hg,c,he,hc,hs⟩ := verticalMixedChow W s _hs Yb eB eY coordinates labels cover
    hcoord chart ha w ι hinj hnum d β hβ hz marks.length ⟨xs.length, by simp [marks]⟩
    powers st x (fun i => hst (x i)) hd
  exact verticalHomologySum V β st x powers hd eY (fun i => complexAnalytification.map (f i))
    hf g hg c he hc hs


end HodgeAtoms
