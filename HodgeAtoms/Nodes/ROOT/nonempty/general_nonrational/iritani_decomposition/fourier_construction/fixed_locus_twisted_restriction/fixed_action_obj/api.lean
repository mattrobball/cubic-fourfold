module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.postcomp_fixed_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] degreeStableMapProperty_isClosed
local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The projection and action have equal values on objects of the action
groupoid whose marked stable map factors through a fixed target. -/
theorem bigJFixed_fixed_action_obj (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (F : Over S) (i : F ⟶ Y.over)
    (hi : ∀ {V : Over S} (g : V ⟶ T.X) (x : V ⟶ F), g • (x ≫ i) = x ≫ i)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
    let hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
    let M := stableMapDMRealization Y n β
    let p := groupSchemeActionProjectionPseudofunctor T.X M
    let a := sliceExtensionActionMorphism hG hS (degreeStableMapStrictSliceAction Y T hT n β)
    ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj V),
    let f := ((stableMapFamily Y n β).obj ⟨V.as.unop,(p.app V).toFunctor.obj z⟩).fiber.of.obj
    ∀ x : f.curve.total ⟶ F.left, x ≫ i.left = f.map ≫ pullback.fst _ _ →
      (a.app V).toFunctor.obj z = (p.app V).toFunctor.obj z := by
  intro hG hS M p a V z f x hx
  let ξ := z.snd.1
  let g := sliceExtensionActionGroupPoint hG hS V.as.unop z
  have he := bigJFixed_postcomp_fixed_obj Y T hT F i hi n β ξ.base g ξ.fiber x hx
  exact congrArg (fun v => (⟨⟨ξ.base,v⟩,z.snd.2⟩ :
    (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj
      (degreeStableMapProperty Y n β).fullsubcategory).Fiber V.as.unop)) he
end HodgeAtoms
