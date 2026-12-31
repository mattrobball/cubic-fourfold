module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.postcomp_iff
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r v



/-- Coherent algebraic torus action on the fixed-degree slice stack of `M_{0,n}(Y, β)`,
whose slice extension is `stableMapDMRealization Y n β`. -/
def degreeStableMapCoherentAction (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    CoherentGroupPresheafAction (yonedaGrp.obj T)
      (degreeStableMapProperty Y n β).fullsubcategory := by
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let A := TargetPresheafAction.ofModObj T Y.over
  exact restrictMarkedMapCoherentAction A n (degreeStableMapProperty Y n β)
    (fun U g ξ hξ =>
      degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
        (torus_postcomp_preserves_degree Y T hT n β U g ξ
          (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hξ))
        ((isStableMap_postcomp_iff ξ.of.obj (A.act U g).hom (A.act_snd U g)).2
          (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hξ)))




/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/



















end HodgeAtoms
