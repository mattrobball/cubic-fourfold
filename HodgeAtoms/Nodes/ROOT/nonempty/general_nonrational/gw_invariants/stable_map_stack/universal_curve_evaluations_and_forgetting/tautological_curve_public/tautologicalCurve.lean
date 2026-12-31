module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import Mathlib.Topology.Compactness.Paracompact

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack




/-- The tautological curve on `M_{0,n}(Y,β)` and its projection to that stack.
`U` is `TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} q piUniv` and `pi` is
`TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} q piUniv`. Both morphisms are strong
transformations on the slice over `S = Spec ℂ` (`Scheme.{0}`) with the same target, the large
marked-curve families restricted along `Over.forget S`: `q` is `degreeForgetfulMorphism`, the
restriction of the general forgetful morphism to stable maps of degree `β` (hom-universe lifted
by `catULift.{1}`), and `piUniv` is the universal-curve projection of
`universalPrestableCurve.{0}` restricted to the slice by `projectionOver S`, hom-universe
lifted by `liftStrongTrans.{1}`, then transported from the small marked-curve stack to the
large families by `markedCurveStackLiftToFamilies`. The base `ℂ` and universe `0` are the
specialization of the fixed-degree realization for the complex variety `Y` (see the node
file). An object is a stable map, a marked curve with any extra section, and an isomorphism of
the forgotten curve with that marked curve. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve"]
def tautologicalCurve (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :=
  let S := Spec (.of ℂ)
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let q := degreeForgetfulMorphism Y n β
  let piUniv :=
    Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
      (markedCurveStackLiftToFamilies n S)
  (TauCeti.Stack.twoFiberProduct.{0, 1, 0, 1} q piUniv, TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} q piUniv)

end HodgeAtoms.Stack
