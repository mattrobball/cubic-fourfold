module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Basic
public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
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


/-- Fiberwise postcomposition functor on the degree-`β` stable-map groupoid for a split torus
acting on a smooth projective complex variety. -/
def degreeStableMapAct (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (op U)) :
    letI := degreeStableMapProperty_isClosed Y n β
    (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ ⥤
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ :=
  let A := TargetPresheafAction.ofModObj T Y.over
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
    (fun ξ =>
      degreeStableMapProperty_intro
        (torus_postcomp_preserves_degree Y T hT n β U g ξ.obj
          (degreeStableMapProperty_degree ξ.property))
        ((isStableMap_postcomp_iff ξ.obj.of.obj (A.act U g).hom (A.act_snd U g)).2
          (degreeStableMapProperty_stable ξ.property)))





/- Scheme-slice specialization of `GroupPresheafSliceAction` to the group presheaf of points. -/



















end HodgeAtoms
