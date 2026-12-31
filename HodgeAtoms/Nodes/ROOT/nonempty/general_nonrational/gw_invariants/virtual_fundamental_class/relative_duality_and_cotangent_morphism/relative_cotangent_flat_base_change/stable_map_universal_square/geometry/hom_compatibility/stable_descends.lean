module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A marked map is stable as soon as its restriction along a surjective morphism of the base is
stable. -/
theorem stableMapObjectProperty_of_surjective {S Y : Scheme.{u}} (sY : Y ⟶ S)
    [LocallyOfFiniteType sY] (n : ℕ) {A A' : Over S} (g : A' ⟶ A) [Surjective g.left]
    (ξ : (markedMapSlicePseudofunctor sY n).obj ⟨op A⟩)
    (h : (stableMapObjectProperty sY n).prop ⟨op A'⟩
      (((markedMapSlicePseudofunctor sY n).map g.op.toLoc).toFunctor.obj ξ)) :
    (stableMapObjectProperty sY n).prop ⟨op A⟩ ξ := by
  let M : MarkedMapObject sY A.hom n := ξ
  have h1 : (M.of.obj.pullback g.left).IsStableMap := 
    PrestableMap.IsStableMap.of_postcomp _
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _)) h
  exact PrestableMap.IsStableMap.of_pullback g.left h1

/-- A marked map is stable of class `β` as soon as its restriction along a surjective morphism of
the base is stable of class `β`. -/
theorem degreeStableMapProperty_of_surjective (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {A A' : Over (Spec (.of ℂ))} (g : A' ⟶ A) [Surjective g.left]
    (ξ : (markedMapSlicePseudofunctor Y.structureMap n).obj ⟨op A⟩)
    (h : (degreeStableMapProperty Y n β).prop ⟨op A'⟩
      (((markedMapSlicePseudofunctor Y.structureMap n).map g.op.toLoc).toFunctor.obj ξ)) :
    (degreeStableMapProperty Y n β).prop ⟨op A⟩ ξ := by
  have : Smooth Y.structureMap := Y.smooth
  refine degreeStableMapProperty_intro ?_ (stableMapObjectProperty_of_surjective Y.structureMap n g ξ
    (degreeStableMapProperty_stable h))
  have h1 := (homdeg_base_loci Y n A ξ).2.2.2.2.2 β PUnit.{1} (fun _ => A') (fun _ => g)
    (fun s => ⟨⟨⟩, g.left.surjective s⟩)
  exact h1.2 fun _ => degreeStableMapProperty_degree h

end HodgeAtoms.Stack
