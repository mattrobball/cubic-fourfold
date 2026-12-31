module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.construction.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Even with no represented class, geometric values require the existence of a
marked family. The shared target gives such a family, and all coefficients vanish. -/
theorem geometricBorelDescendantValue_of_empty_fiber
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : IsRankOneTorusAction Y) (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (empty : IsEmpty (representedStableMapNumericalFiber Y d))
    (ins : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin n → ℕ) :
    IsGeometricBorelDescendantValue Y n d ins a 0 := by
  classical
  have zero (s : ℕ) (F : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
      n s (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (x : Fin n → DirectSum ℕ (fun j => ↥((borelApproximation (ComplexPoint Y.over) s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (q : ℕ) :
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) F x a q = 0 := by
    apply finiteBorelDescendantCoefficient_component_eq_zero
    intro c
    exact (empty.false c).elim
  have existsStage := fun s => exists_rankOne_geometricStage_of_ranks Y action n s
    (fun c : representedStableMapNumericalFiber Y d => c.val.2) (fun c => (empty.false c).elim)
  choose stages mark using existsStage
  have compat : (fun {P Q : Prop} (_ : P → Q → _) => Q)
      (representedBorelDescendantAssembly Y n d stages ins a
        (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a)) := by
    intro s t q hst hq
    rw [zero t (stages t) _ q, zero s (stages s) _ q, map_zero]
  have allZero (F : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
      (m : ∀ s (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((F s).reindex (fun _ : PUnit.{1} => c)))
      (h : (fun {P Q : Prop} (_ : P → Q → _) => Q)
        (representedBorelDescendantAssembly Y n d F ins a
          (stableMapBorelDescendantDegreeBound Y n d (fun i => (ins i).support) a))) :
      Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) 0 =
        geometricBorelDescendantIntegral Y n d ins a F m h := by
    rw [map_zero]
    apply DirectSum.ext
    intro q
    rw [geometricBorelDescendantIntegral_component Y n d ins a F m h q,
      zero q (F q) _ q, map_zero]
    rfl
  exact ⟨⟨stages, mark, compat, allZero stages mark compat⟩, allZero⟩

end HodgeAtoms
