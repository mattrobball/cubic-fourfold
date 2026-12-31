module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.three_point_primary.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.pairing_stage.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)]

theorem IsGeometricStableMapBorelStage.complexOrientation
    {n s : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {st : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s st) :
    letI := st.hausdorff
    letI := st.compact
    letI := st.charts
    BorelStageComplexOrientation s st.orientation := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, _, _, -, hstage⟩ := h
  exact hstage.1

theorem IsGeometricStableMapBorelStage.threePoint_dimension
    {s : ℕ} {st : FiniteBorelDescendantStage PUnit.{1} 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y 3 0 s st) :
    ((TopologicalSpace.dim Y.over.left + s : ℕ) : ℤ) = st.v PUnit.unit + s := by
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  rw [h.v_eq, gwVirtualDimension_eq Y (TopologicalSpace.dim Y.over.left) 3 0]
  simp

attribute [local instance] Classical.propDecidable

theorem geometricBorelDescendantIntegral_threePoint_component
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (ins : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y 0) 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ s (c : representedStableMapNumericalFiber Y 0),
      IsGeometricStableMapBorelStage Y 3 c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))
    (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y 3 0 stages ins (fun _ => 0)
        (stableMapBorelDescendantDegreeBound Y 3 0 (fun i => (ins i).support) (fun _ => 0))))
    (r s : ℕ) (hrs : r ≤ s) :
    ∃ (st : FiniteBorelDescendantStage PUnit.{1} 3 s (2 * s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (h : IsGeometricStableMapBorelStage Y 3 0 s st),
      letI := st.hausdorff
      letI := st.charts
      letI := st.compact
      letI := st.integral
      letI := st.noetherian
      letI := st.projective
      letI := st.finiteType
      let t := TopologicalSpace.dim Y.over.left + s
      let i := PUnit.unit
      let vir := (Equiv.ofBijective _ (st.homotopy i)).symm (st.cone i)
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ st.P.left (t : ℤ)).choose
      let z : Homology ℚ (TopCat.of (ComplexPoint st.P)) (2 * t) :=
        projectiveCycleClass st.P (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
            (chowProperPushforward ℂ (t : ℤ) (st.hM i) st.hP (st.ev i) (st.proper i)
              (h.threePoint_dimension.symm ▸ vir)))
      geometricBorelDescendantIntegral Y 3 0 ins (fun _ => 0) stages mark compat r =
        borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} r s hrs
          ((HomologicalComplex.homologyMap
            ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit s)).inv r).hom
            (virtualBorelPushforward ℂ (2 * s) (2 * t) st.orientation st.p
              (qToCHomology _ (2 * t) z)
              (externalCupProduct ℂ 3 st.pr (fun j =>
                borelStageRestriction (ComplexPoint Y.over) s (ins j))) r)) := by
  obtain ⟨st, h, he⟩ := finiteBorelDescendantCoefficient_zero_reindex Y 3 s (stages s) (mark s)
  refine ⟨st, h, ?_⟩
  dsimp only
  rw [geometricBorelDescendantIntegral_component_of_le Y 3 0 ins _ stages mark compat r s hrs,
    he, finiteBorelDescendantCoefficient_threePoint_primary _ st _ h.threePoint_dimension]

end HodgeAtoms
