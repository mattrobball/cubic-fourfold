module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
import all HodgeAtoms.Nodes.change.geometric_borel_descendant_integral

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

attribute [local instance] Classical.propDecidable

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
  [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
  (insertions : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) j)))
  (a : Fin n → ℕ)
  (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
    (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
  (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
    IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c)))

/-- The geometric descendant integral is the represented assembly applied to
the boundedness proof from the degree-support theorem and the compatibility
proof. -/
theorem geometricBorelDescendantIntegral_eq :
    let bound := stableMapBorelDescendantDegreeBound Y n d (fun i => (insertions i).support) a
    let integrate := representedBorelDescendantAssembly Y n d stages insertions a bound
    ∀ (compat : (fun {P Q : Prop} (_ : P → Q → _) => Q) integrate),
      geometricBorelDescendantIntegral Y n d insertions a stages mark compat =
        representedBorelDescendantAssembly Y n d stages insertions a bound
          (stableMapBorelDescendantDegreeSupport Y n d insertions a stages mark).1 compat := by
  intro bound integrate compat
  rfl

end HodgeAtoms
