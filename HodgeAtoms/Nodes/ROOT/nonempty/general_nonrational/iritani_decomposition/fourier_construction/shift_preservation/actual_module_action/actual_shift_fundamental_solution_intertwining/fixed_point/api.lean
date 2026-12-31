module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import all HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import all HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import all HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
  (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
  {r : ℕ} (ρ : GTor(r) ⟶ T)

local notation "DM" => stableMapEquivariantChowStack Y T hT n β ρ

/-- A point of the marked evaluation over the identity of the base yields a
stable map over the complex point with that evaluation. -/
theorem stableMapMarkedEvaluationOver_realized (j : Fin n)
    (t : (DM).toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩)
    (x : ComplexPoint Y.over)
    (ht : pt (yoneda.obj Y.scheme)
      (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op S⟩).toFunctor.obj t) = x.left) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∃ f : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)),
      f.toStableMap.obj.of.obj.ev j ≫ Limits.pullback.fst Y.structureMap (𝟙 S) = x.left := by
  let _ : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  let _ := degreeStableMapProperty_isClosed Y n β
  obtain ⟨u, q, hq⟩ := exists_inclFibre_obj_eq (F := (DM).stack.val) (V := S) t
  have he : (degreeEvaluationOver Y n β (Over.mk u) j q).left = x.left := by
    let e : (DM).stack.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
      stableMapSliceMarkedEvaluation Y n β j
    have h := (sliceStackMapToScheme (X := (DM).stack) e).property (Over.mk u) q
    have h' := eq_of_heq h
    have ht0 := (congrArg (fun z => pt (yoneda.obj Y.scheme)
      (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op S⟩).toFunctor.obj z)) hq).trans ht
    have hpt := congrArg (pt (yoneda.obj Y.scheme) (T := (Over.mk u).left)) h'
    have hm := congrArg (fun a : Over.mk u ⟶ Y.over => a.left)
      (stableMapSliceMarkedEvaluation_obj Y n β j (Over.mk u) q)
    exact hm.symm.trans (hpt.symm.trans ht0)
  have hu : u = 𝟙 S := by
    calc
      u = (degreeEvaluationOver Y n β (Over.mk u) j q).left ≫ Y.over.hom := (Over.w (degreeEvaluationOver Y n β (Over.mk u) j q)).symm
      _ = 𝟙 S := by rw [he]; exact Over.w x
  subst u
  let q' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk (𝟙 S))⟩ := q
  have hd := degreeStableMapProperty_degree q'.property
  have hs := degreeStableMapProperty_stable q'.property
  let _ := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hc := markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n (Over.mk (𝟙 S)) q'.obj β hd
  refine ⟨⟨⟨q'.obj, hs⟩, hc⟩, ?_⟩
  have heval := degreeEvaluationOver_left Y n β (Over.mk (𝟙 S)) j q'
  rw [← Category.assoc, PrestableMap.marking_comp_map] at heval
  exact heval.symm.trans he

/-- Forget the fixing and read the attaching evaluation in the two-fibre product. -/
theorem seidelFixedPreimagePoint (j : Fin n) (F : Over S) (i : F ⟶ Y.over)
    (R : StableMapFixedPresentation Y T hT n β ρ) (x : ComplexPoint F) :
    let P := stableMapFixedEvaluationPreimage Y T hT n β ρ j F
      (StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)) R
    letI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ t : P.1.X.toSchPseudofunctor.obj ⟨op S⟩,
      pt (yoneda.obj F.left) ((P.2.2.left.app ⟨op S⟩).toFunctor.obj t) = x.left →
      ∃ f : GenusZeroStableMap Y.over n β (Over.mk (𝟙 S)),
        f.toStableMap.obj.of.obj.ev j ≫ Limits.pullback.fst Y.structureMap (𝟙 S) = (x ≫ i).left := by
  intro P t ht
  refine stableMapMarkedEvaluationOver_realized Y T hT n β ρ j
    ((P.2.1.left.app ⟨op S⟩).toFunctor.obj t) (x ≫ i) ?_
  have h := hom_eq (yoneda.obj Y.scheme) t.iso.hom
  exact h.trans (congrArg (fun a : S ⟶ F.left => a ≫ i.left) ht)

end HodgeAtoms
