module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.star_weight
import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vertical_cycles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.novikov_connection.character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_vertical_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group.api

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem geometricBorelStage_divisor_models_homeomorph
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (L : ℕ) :
    let HW := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let DW := effectiveNumericalCurveClasses W.structureMap
    ∀ (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
      (degreeW : Fin (L + 1) → ℕ)
      (_homogeneousW : ∀ j k, k ≠ degreeW j → (bW j) k = 0)
      (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
      (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (s : ℕ) (_hs : 2 ≤ s) (_hl : TopologicalSpace.dim W.scheme ≤ s),
      ∃ (Y : SmoothProjectiveComplexVariety)
        (_hdim : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
        (A : InvertibleSheaf Y.scheme) (_hA : IsAmple Y.scheme A)
        (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
          List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses Y.structureMap)
        (res : HW →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (c : ℂ)
        (b : Module.Basis (Fin ((s+1)*(L+1))) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        OrdinaryFundamentalSolutionInputs Y B cor ∧ Function.Injective ι ∧
        (∀ x y d, x + y = ι d → ∃ u v, x = ι u ∧ y = ι v) ∧
        (∃ e : ComplexPoint Y.over ≃ₜ borelApproximation (ComplexPoint W.over) s,
          ∀ x, res x = ordinaryCohomologyPullback ℂ e.toContinuousMap
            (borelStageRestriction (ComplexPoint W.over) s x)) ∧
        Function.Surjective res ∧ c ≠ 0 ∧
        (∀ x y, B (res x) (res y) = c * (BW x y).coeff s) ∧
        (∀ d k xs y, cor (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s) ∧
        (∀ (r : ℂ) x, res (Polynomial.C r • x) = r • res x) ∧
        (∀ x, res ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0) ∧
        (∀ x y, res (x*y) = res x * res y) ∧
        (2 < s → ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2,
          letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
          letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
            inferInstanceAs (LocallyOfFiniteType Y.structureMap)
          letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
          letI := _hdim
          ∃ η : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
            res (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint W.over) k : Type)) 2 ξ) =
              DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 η ∧
            ∀ d, (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose η (ι d).1 =
              equivariantDegreeTwoCharacter W ξ d) ∧
        ∀ (k : Fin (s+1)) (o : Fin (L+1)),
          b (finProdFinEquiv (k,o)) = res ((Polynomial.X ^ k.val : Polynomial ℂ) • bW o) ∧
          ∃ y, b (finProdFinEquiv (k,o)) = DirectSum.of
            (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degreeW o + 2*k.val) y := by
      intro HW DW bW degreeW homogeneousW BW corW hIn s hs hl
      let : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
      obtain ⟨stage,hstage⟩ := geometricInputs_one_mark_stage W s BW corW hIn
      let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s+1) (by omega)
      let B := a₀.pair.quotient
      let := a₀.pair.action
      let := a₀.pair.torsorObject.act
      obtain ⟨Y,eB,eY,coords,labels,cover,e,hcoords,hchart,ha,_,_⟩ :=
        geometricBorelStage_unpack_target W 1 0 s stage hstage
      have : IsIntegral B.left := mkStandardStablePair_quotient_isIntegral 1 0 (s+1) (by omega)
      have : IsProjective B.hom := mkStandardStablePair_quotient_isProjective 1 1 0 (s+1) (by omega)
      have hb : SmoothOfRelativeDimension s B.hom := by
        have h := pair_quotient_smoothOfRelativeDimension 1 (k := ℂ) a₀
        have hd : a₀.pair.dimension = s+1 := mkStandardStablePair_rankOne_dimension 1 0 s _
        rw [hd, Nat.add_sub_cancel] at h
        exact h
      have : Smooth B.hom := hb.smooth
      have hv := borelStage_singleton_product B Y
        (@isIntegral_of_iso _ _ ((Over.forget (Spec (CommRingCat.of ℂ))).mapIso e) stage.integral)
        ((congrArg IsProjective e.inv.w).mp
          (isProjective_comp_iso ((Over.forget (Spec (CommRingCat.of ℂ))).mapIso e.symm) stage.projective))
      have := hv.1
      have := hv.2
      have := SmoothOfRelativeDimension.of_isIntegral W.over.hom
      have := associatedBundle_smooth_dimension ha (TopologicalSpace.dim W.over.left)
      have htotal : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left + s)
          ((Over.map a₀.pair.quotient.hom).obj Y).hom :=
        smoothOfRelativeDimension_comp (TopologicalSpace.dim W.over.left) s Y.hom B.hom
      let V : SmoothProjectiveComplexVariety :=
        { scheme := ((Over.map B.hom).obj Y).left
          structureMap := ((Over.map B.hom).obj Y).hom
          smooth := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim W.over.left + s) _ }
      obtain ⟨hdim,⟨A,hA⟩,ι,hι,hj⟩ := associatedBundle_effective_embedding W ha hchart L bW
      have hdown := associatedBundle_effective_summands W ha hchart ι hj
      obtain ⟨Bs,corS,hS⟩ := ordinaryFSInputsExist V
      let R := (ordinaryCohomologyPullback ℂ eY.toContinuousMap).toLinearMap.comp
        (borelStageRestriction (ComplexPoint W.over) s)
      obtain ⟨u,hu,hread⟩ := geometricBorel_top_coefficient s
      have htrace : ∃ tr : borelStageFamily PUnit s (2*s) →ₗ[ℂ] ℂ,
          Function.Injective tr ∧
          ∀ (d : DW) (k : ℕ) (xs : List HW) (y : HW),
          let marks := xs ++ [y]
          ∀ st : FiniteBorelDescendantStage (representedStableMapNumericalFiber W d)
            marks.length s (2*s) (borelApproximation (ComplexPoint W.over) s)
              (borelApproximation PUnit s),
          (∀ z : representedStableMapNumericalFiber W d,
            IsGeometricStableMapBorelStage W marks.length z.val.2 s
              (st.reindex (fun _ : PUnit.{1} => z))) →
          corS (ι d) k (xs.map R) (R y) =
            tr (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2*s)
              ((finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber W d)
                Prod.fst (fun z => z.2 ∈ representedStableMapHomologyClasses W.over z.1)
                (mem_representedStableMapNumericalFiber W d) st
                (fun j => borelStageRestriction (ComplexPoint W.over) s (marks.get j))
                (fun i => if i.val = xs.length then k else 0)) (2*s))) := by
        let := stage.hausdorff
        let := stage.compact
        let := stage.charts
        have hor := IsGeometricStableMapBorelStage.complexOrientation hstage
        have top : ∃ tr : borelStageFamily PUnit s (2*s) →ₗ[ℂ] ℂ,
            Function.Injective tr ∧ ∀ (X : TopCat) (v : ℕ)
            (p : X ⟶ borelApproximation PUnit s) (z : Homology ℂ X v)
            (w : OrdinaryCohomologyRing X ℂ),
            tr (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2*s)
              (virtualBorelPushforward ℂ (2*s) v stage.orientation p z w (2*s))) =
              (X.singularKronecker ℂ v (w v)).hom z := by
          obtain ⟨tr,ht,htr⟩ := borelStage_trace_injective s stage.orientation
          refine ⟨tr, ht, ?_⟩
          intro X v p z w
          refine (htr _).trans (Eq.trans ?_ (kronecker_cap_pushforward p v z (w v)))
          refine congrArg (fun u : Homology ℂ (borelApproximation PUnit s) 0 =>
            (borelApproximation PUnit s).singularHomology₀ε (ModuleCat.of ℂ ℂ) u) ?_
          exact (tauCap_capFundamentalClass_modelFun ℂ (2*s) 0 (Nat.add_zero (2*s))
            stage.orientation (cohomologyModelInvFun ℂ (borelApproximation PUnit s) (2*s)
              (virtualBorelPushforward ℂ (2*s) v stage.orientation p z w (2*s)))).symm.trans
            (virtualBorelPushforward_top_cap stage.orientation p z w)
        obtain ⟨tr,ht,he⟩ := top
        refine ⟨tr,ht,?_⟩
        intro d k xs y marks st hst
        by_cases hun : d = 0 ∧ marks.length < 3
        · rw [finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ _ _ _ hun,
            DirectSum.zero_apply, map_zero, map_zero, hun.1, map_zero]
          have hl : (xs.map R).length + 1 < 3 := by
            simpa [marks] using hun.2
          have hc := ordinaryCorrelator_eq_complexDescendantCorrelator V Bs corS hS
            0 k _ (xs.map R).get (R y)
          rw [List.ofFn_get, complexDescendantCorrelator_two_unstable V _ hl] at hc
          exact hc
        let powers : Fin marks.length → ℕ := fun i => if i.val = xs.length then k else 0
        let g := fun j => borelStageRestriction (ComplexPoint W.over) s (marks.get j)
        let r := fun x => (stageCappedCycle st x powers).1
        have hv : corS (ι d) k (xs.map R) (R y) =
            ∑ x : representedStableMapNumericalFiber W d, if h : 0 ≤ r x then
              ((TopCat.of (ComplexPoint st.P)).singularKronecker ℂ (2 * (r x).toNat)
                (externalCupProduct ℂ marks.length st.pr g (2 * (r x).toNat))).hom
                (qToCHomology _ _ (stageEvaluationCycle st x powers (r x).toNat
                  (Int.toNat_of_nonneg h).symm))
            else 0 := by
          let Z := TopCat.of (ComplexPoint (schemePower V.over marks.length))
          let eV : TopCat.of (ComplexPoint V.over) ⟶ borelApproximation (ComplexPoint W.over) s :=
            TopCat.ofHom eY.toContinuousMap
          have cycles : ∃ f : representedStableMapNumericalFiber W d →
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
            exact geometricBorelStage_verticalCycles W s hs Y eB eY coords labels cover
              hcoords hchart ha ι hι hj d k xs y hun st hst
          obtain ⟨f, hf, hsum⟩ := cycles
          exact (ordinaryCorrelator_eq_sum_fixed V Bs corS hS (ι d) k R xs y).trans
            (verticalEvaluationSum V (ι d) st powers eV f hf hsum g)
        rw [hv, finiteBorelDescendantCoefficient_eq_sum_cycles _ _ _ _ _ st g powers hun
          r (fun _ => rfl), DirectSum.sum_apply, map_sum, map_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split
        · have ho := IsGeometricStableMapBorelStage.reindex_orientation (hst x)
          rename_i hx
          let z := qToCHomology _ _ (stageEvaluationCycle st x powers (r x).toNat
            (Int.toNat_of_nonneg hx).symm)
          let w := externalCupProduct ℂ marks.length st.pr g
          have heq := virtualBorelPushforward_borelStageComplexOrientation_eq ℂ s _
            st.charts stage.charts st.orientation stage.orientation ho hor st.p z w
          exact (he _ _ st.p z w).symm.trans
            (congrArg (fun a => tr (cohomologyModelInvFun ℂ (borelApproximation PUnit s)
              (2*s) (a (2*s)))) heq.symm)
        · rw [DirectSum.zero_apply, map_zero, map_zero]
      have hcomp : ∃ c : ℂ, c ≠ 0 ∧ ∀ d k (xs : List HW) (y : HW),
          corS (ι d) k (xs.map R) (R y) = c * (corW d k xs y).coeff s := by
        obtain ⟨tr,hinj,htr⟩ := htrace
        refine ⟨tr u, fun he => hu (hinj (he.trans (map_zero tr).symm)), ?_⟩
        intro d k xs y
        obtain ⟨st,hst,htop⟩ := hread W _ d _ _ _ (hIn.2 d k xs y)
        rw [htr d k xs y st hst, htop, map_smul, smul_eq_mul, mul_comm]
      obtain ⟨c,hc,hC⟩ := hcomp
      have hunit : R 1 = 1 := by
        have h := borelStageRestriction_one (ComplexPoint W.over) s
        erw [atStage_eq_atStageMap, atStageMap_eq_borelStageRestriction] at h
        exact (congrArg (ordinaryCohomologyPullback ℂ eY.toContinuousMap) h).trans
          (map_one _)
      have hP (x y : HW) : Bs (R x) (R y) = c * (BW x y).coeff s := by
        have h := hC 0 0 [1,x] y
        rw [map_zero, List.map_cons,List.map_cons,List.map_nil,hunit,
          (ordinaryFundamentalSolutionInputs_unique_and_unit V).2 Bs corS hS,
          geometricBorel_cor_zero_unit_pairing W borelLambda_aeval_punit_injective BW corW hIn] at h
        exact h
      have vi : IsIntegral V.over.left := V.isIntegral
      have vs : Smooth V.over.hom := V.smooth
      have vp : IsProjective V.over.hom := V.projective
      have vd := SmoothOfRelativeDimension.of_isIntegral V.over.hom
      have vd' : SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left) V.structureMap := vd
      have vdp : SmoothOfRelativeDimension (TopologicalSpace.dim V.over.left)
          (V.over.left ↘ Spec (CommRingCat.of ℂ)) := vd
      have vpp : IsProper (V.over.left ↘ Spec (CommRingCat.of ℂ)) :=
        inferInstanceAs (IsProper V.over.hom)
      have hn : 2 * TopologicalSpace.dim V.over.left ≤ 4*s := by
        change TopologicalSpace.dim V.over.left = TopologicalSpace.dim W.scheme + s at hdim
        omega
      obtain ⟨hsur,hconst,hnil,bs,hbs⟩ := borelStage_model_basis (ComplexPoint W.over) s eY
        Bs _ hn (fun i j hij x y => bulkPairing_eq_zero_of_degree_ne V Bs corS hS i j x y hij)
        c hc L BW hP bW degreeW homogeneousW
      refine ⟨V,vd,A,hA,Bs,corS,ι,R.toAddMonoidHom,c,bs,hS,hι,hdown,⟨eY, fun _ => rfl⟩,hsur,hc,hP,hC,
        hconst,hnil,?_,?_,hbs⟩
      · intro x y
        exact (congrArg (ordinaryCohomologyPullback ℂ eY.toContinuousMap)
          (borelStageRestriction_mul (ComplexPoint W.over) s x y)).trans (map_mul _ _ _)
      intro hs' ξ
      let t : TopCat.of (ComplexPoint V.over) ⟶ borelApproximation (ComplexPoint W.over) s :=
        TopCat.ofHom eY.toContinuousMap
      refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        t 2).hom (borelStageComponent (ComplexPoint W.over) s 2 ξ), ?_, ?_⟩
      · exact (congrArg (ordinaryCohomologyPullback ℂ eY.toContinuousMap)
          (borelStageRestriction_of (ComplexPoint W.over) s 2 ξ)).trans
          (Stack.ordinaryCohomologyPullback_lof ℂ t 2 _)
      intro d
      let v : Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ) :=
        ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (s+1) → ℂ); simp⟩
      obtain ⟨w, hw⟩ := coords.surjective v
      let p := (Over.homMk (W.over.hom ≫ w.left) (by
        rw [Category.assoc, w.w]; exact Category.comp_id _) : W.over ⟶ a₀.pair.torsorObject.E)
      let j : W.over ⟶ V.over := lift p (𝟙 W.over) ≫ cover
      have he : complexAnalytification.map j ≫ t = borelFibreInclusion (ComplexPoint W.over) s := by
        ext x
        refine (borelFibre_marked hchart w x).trans ?_
        rw [hw]
        exact (borelFibreInclusion_apply (Y := ComplexPoint W.over) s x).symm
      obtain ⟨hcl, hιw⟩ := (hj w).2
      have : IsClosedImmersion j.left := hcl
      rw [← hιw, BlowupCoefficientRings.numericalInclusionPushforward_coe]
      exact borelStage_numericalCharacter W V hs' j t he ξ d

theorem geometricBorelStage_divisor_models
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (L : ℕ) :
    let HW := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let DW := effectiveNumericalCurveClasses W.structureMap
    ∀ (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
      (degreeW : Fin (L + 1) → ℕ)
      (_homogeneousW : ∀ j k, k ≠ degreeW j → (bW j) k = 0)
      (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
      (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (s : ℕ) (_hs : 2 ≤ s) (_hl : TopologicalSpace.dim W.scheme ≤ s),
      ∃ (Y : SmoothProjectiveComplexVariety)
        (_hdim : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
        (A : InvertibleSheaf Y.scheme) (_hA : IsAmple Y.scheme A)
        (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
          List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses Y.structureMap)
        (res : HW →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (c : ℂ)
        (b : Module.Basis (Fin ((s+1)*(L+1))) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        OrdinaryFundamentalSolutionInputs Y B cor ∧ Function.Injective ι ∧
        (∀ x y d, x + y = ι d → ∃ u v, x = ι u ∧ y = ι v) ∧
        Function.Surjective res ∧ c ≠ 0 ∧
        (∀ x y, B (res x) (res y) = c * (BW x y).coeff s) ∧
        (∀ d k xs y, cor (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s) ∧
        (∀ (r : ℂ) x, res (Polynomial.C r • x) = r • res x) ∧
        (∀ x, res ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0) ∧
        (∀ x y, res (x*y) = res x * res y) ∧
        (2 < s → ∀ ξ : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W.over) 2,
          letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
          letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
            inferInstanceAs (LocallyOfFiniteType Y.structureMap)
          letI : SecondCountableTopology (ComplexPoint Y.over) := ComplexPoint.secondCountableTopology Y.over
          letI := _hdim
          ∃ η : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
            res (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ)
              (ComplexPoint W.over) k : Type)) 2 ξ) =
              DirectSum.of (fun k => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2 η ∧
            ∀ d, (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose η (ι d).1 =
              equivariantDegreeTwoCharacter W ξ d) ∧
        ∀ (k : Fin (s+1)) (o : Fin (L+1)),
          b (finProdFinEquiv (k,o)) = res ((Polynomial.X ^ k.val : Polynomial ℂ) • bW o) ∧
          ∃ y, b (finProdFinEquiv (k,o)) = DirectSum.of
            (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degreeW o + 2*k.val) y := by
      intro HW DW bW degreeW homogeneousW BW corW hIn s hs hl
      obtain ⟨V,vd,A,hA,Bs,corS,ι,R,c,bs,hS,hι,hdown,_,rest⟩ :=
        geometricBorelStage_divisor_models_homeomorph W L bW degreeW homogeneousW BW corW hIn s hs hl
      exact ⟨V,vd,A,hA,Bs,corS,ι,R,c,bs,hS,hι,hdown,rest⟩

theorem geometricBorelStage_models
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (L : ℕ) :
    let HW := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) HW := Module.compHom HW (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    let DW := effectiveNumericalCurveClasses W.structureMap
    ∀ (bW : Module.Basis (Fin (L + 1)) (Polynomial ℂ) HW)
      (degreeW : Fin (L + 1) → ℕ)
      (_homogeneousW : ∀ j k, k ≠ degreeW j → (bW j) k = 0)
      (BW : HW ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) HW)
      (corW : DW → ℕ → List HW → Module.Dual (Polynomial ℂ) HW)
      (_hIn : GeometricBorelFundamentalSolutionInputs W BW corW)
      (s : ℕ) (_hs : 2 ≤ s) (_hl : TopologicalSpace.dim W.scheme ≤ s),
      ∃ (Y : SmoothProjectiveComplexVariety)
        (_hdim : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
        (A : InvertibleSheaf Y.scheme) (_hA : IsAmple Y.scheme A)
        (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
          Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
          List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
            Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
        (ι : effectiveNumericalCurveClasses W.structureMap →+
          effectiveNumericalCurveClasses Y.structureMap)
        (res : HW →+ OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (c : ℂ)
        (b : Module.Basis (Fin ((s+1)*(L+1))) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)),
        OrdinaryFundamentalSolutionInputs Y B cor ∧ Function.Injective ι ∧
        (∀ x y d, x + y = ι d → ∃ u v, x = ι u ∧ y = ι v) ∧
        Function.Surjective res ∧ c ≠ 0 ∧
        (∀ x y, B (res x) (res y) = c * (BW x y).coeff s) ∧
        (∀ d k xs y, cor (ι d) k (xs.map res) (res y) = c * (corW d k xs y).coeff s) ∧
        (∀ (r : ℂ) x, res (Polynomial.C r • x) = r • res x) ∧
        (∀ x, res ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0) ∧
        ∀ (k : Fin (s+1)) (o : Fin (L+1)),
          b (finProdFinEquiv (k,o)) = res ((Polynomial.X ^ k.val : Polynomial ℂ) • bW o) ∧
          ∃ y, b (finProdFinEquiv (k,o)) = DirectSum.of
            (fun r => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degreeW o + 2*k.val) y := by
      intro HW DW bW degreeW homogeneousW BW corW hIn s hs hl
      obtain ⟨V,vd,A,hA,Bs,corS,ι,R,c,bs,hS,hι,hdown,hsur,hc,hP,hC,hconst,hnil,_,_,hbs⟩ :=
        geometricBorelStage_divisor_models W L bW degreeW homogeneousW BW corW hIn s hs hl
      exact ⟨V,vd,A,hA,Bs,corS,ι,R,c,bs,hS,hι,hdown,hsur,hc,hP,hC,hconst,hnil,hbs⟩

end HodgeAtoms
