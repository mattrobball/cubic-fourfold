module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b»
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- Use the genuine finite fibre of represented homology classes in the numerical
descendant assembly. A pair records its numerical degree without assigning
a numerical degree to an arbitrary class of singular homology. This is the
abstract coefficient for the supplied stages: identification with the numerical
descendant Gromov-Witten invariant holds under the sufficient geometric
hypotheses in the node (algebraic torus action and genuine stable-map stages
with evaluations, virtual classes, cotangent-line operators and
pushforwards); those hypotheses are not necessary. -/
@[blueprint "represented_borel_descendant_assembly"]
def representedBorelDescendantAssembly (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :=
  @tequivariantGromovWittenDescendantTheory _ _ _ (Classical.decEq _) n d
    (representedStableMapNumericalFiber Y d) Prod.fst
    (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
    (private_decl% (mem_representedStableMapNumericalFiber Y d)) (ComplexPoint Y.over) _ _ _

end HodgeAtoms
