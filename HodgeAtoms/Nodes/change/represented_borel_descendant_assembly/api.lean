module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly
import all HodgeAtoms.Nodes.change.represented_borel_descendant_assembly

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

variable (Y : SmoothProjectiveComplexVariety)
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
  (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
    (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
  (insertions : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) j)))
  (a : Fin n → ℕ) (bound : ℕ)

open Classical in
/-- The represented descendant assembly is the tequivariant descendant theory. -/
theorem representedBorelDescendantAssembly_eq :
    let insertionAt := fun s =>
      DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation (ComplexPoint Y.over) s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion (ComplexPoint Y.over) s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion (ComplexPoint Y.over) j s hj).op).hom
              (finiteBorelCohomologyStability (ComplexPoint Y.over) j s j hj (by omega))).symm.toLinearMap)
    let value := fun s =>
      finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stages s)
        (fun i => insertionAt s (insertions i)) a
    ∀ (bounded : ∀ s q, q ≤ 2 * s → bound < q → value s q = 0)
      (compatible : ∀ s t q (hst : s ≤ t), q ≤ 2 * s →
        cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst) (value t q) = value s q),
      representedBorelDescendantAssembly Y n d stages insertions a bound bounded compatible =
        tequivariantGromovWittenDescendantTheory d (representedStableMapNumericalFiber Y d)
          Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y d) (ComplexPoint Y.over) stages insertions a
          bound bounded compatible := by
  intro insertionAt value bounded compatible
  rfl

end HodgeAtoms
