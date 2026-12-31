module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stable_map_borel_descendant_degree_support
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import Mathlib.Algebra.Group.Pointwise.Set.Small
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.Algebra.Order.Archimedean.Submonoid
public import Mathlib.Algebra.Ring.Subring.Order
public import Mathlib.Algebra.Ring.Subsemiring.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.Topology.Order.Separable
public import TauCeti.Topology.Algebra.ConstMulAction

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The numerical equivariant descendant integral on the actual finite mixed
spaces, with the virtual-dimension bound built in. The final argument is the
stable-range compatibility of the complete evaluation pushforward. -/
@[blueprint "geometric_borel_descendant_integral"]
def geometricBorelDescendantIntegral
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (insertions : Fin n → DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) j)))
    (a : Fin n → ℕ)
    (stages : ∀ s, FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d) n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ s (c : representedStableMapNumericalFiber Y d),
      IsGeometricStableMapBorelStage Y n c.val.2 s ((stages s).reindex (fun _ : PUnit.{1} => c))) :
    let bound := stableMapBorelDescendantDegreeBound Y n d (fun i => (insertions i).support) a
    let integrate := representedBorelDescendantAssembly Y n d stages insertions a bound
    (fun {P Q : Prop} (_ : P → Q → _) => Q) integrate →
      DirectSum ℕ (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit j)) := by
  intro bound integrate compat
  exact integrate (stableMapBorelDescendantDegreeSupport Y n d insertions a stages mark).1 compat

end HodgeAtoms
