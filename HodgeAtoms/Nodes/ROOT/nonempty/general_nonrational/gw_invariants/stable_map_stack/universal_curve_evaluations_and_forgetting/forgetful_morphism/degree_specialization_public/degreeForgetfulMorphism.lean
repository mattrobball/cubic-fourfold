module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack



/-- The degree-β forgetful morphism on the slice presentation of the stable-map realization. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization", expose]
def degreeForgetfulMorphism (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).StrongTrans
      ((Functor.toPseudofunctor (Functor.op (Over.forget (Spec (.of ℂ))))).comp
        (markedCurveFamilies.{0} n)) :=
  @forgetfulMorphismOn _ _ Y.structureMap n _ (degreeStableMapProperty_isClosed Y n β)




end HodgeAtoms.Stack
