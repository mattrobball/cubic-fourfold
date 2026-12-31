module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_base

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))

variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
  (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
  {r : ℕ} (ρ : GTor(r) ⟶ T)

local notation "DM" => stableMapEquivariantChowStack Y T hT n β ρ

/-- A point of the stable-map stack over a base morphism `σ : V ⟶ S` is represented by a slice
object over `σ`, hence by a genus-zero stable map over `σ` whose evaluations are the marked
values of the point; the representing slice object maps isomorphically to the point. -/
theorem stableMapDual_realize {V : Scheme.{0}} (σ : V ⟶ S) [LocallyOfFiniteType σ]
    (w : (DM).toStackOver.X.toSchPseudofunctor.obj ⟨op V⟩)
    (hw : (((DM).toStackOver.toBase.app ⟨op V⟩).toFunctor.obj w).down.as = σ) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI : LocallyOfFiniteType (Over.mk σ).hom := inferInstanceAs (LocallyOfFiniteType σ)
    ∃ (q : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk σ)⟩)
      (f : GenusZeroStableMap Y.over n β (Over.mk σ)),
      f.toStableMap.obj.of.obj = q.obj.of.obj ∧
      (∀ j, f.toStableMap.obj.of.obj.ev j ≫ Limits.pullback.fst Y.structureMap σ =
        (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op V⟩).toFunctor.obj
          w).down.as) ∧
      Nonempty (((inclFibre (F := (DM).stack.val) V σ).obj q) ≅ w) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let _ : LocallyOfFiniteType (Over.mk σ).hom := inferInstanceAs (LocallyOfFiniteType σ)
  obtain ⟨u, q₀, hq⟩ := exists_inclFibre_obj_eq (F := (DM).stack.val) (V := V) w
  have hmem : ∀ j : Fin n,
      (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op V⟩).toFunctor.obj
        w).down.as ≫ Y.over.hom = σ := by
    intro j
    have h := stackOverHom_value_base (stableMapMarkedEvaluationOver Y T hT n β ρ j)
      V w _ rfl
    rwa [hw] at h
  have he : ∀ j : Fin n, (degreeEvaluationOver Y n β (Over.mk u) j q₀).left =
      (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op V⟩).toFunctor.obj
        w).down.as := by
    intro j
    let x : Over.mk u ⟶ Y.over := Over.homMk _ (by
      have h := stackOverHom_value_base (stableMapMarkedEvaluationOver Y T hT n β ρ j)
        V w _ rfl
      have h1 : (((DM).toStackOver.toBase.app ⟨op V⟩).toFunctor.obj w).down.as = u := by
        rw [← hq]
        rfl
      rwa [h1] at h)
    let e : (DM).stack.val ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
      stableMapSliceMarkedEvaluation Y n β j
    have h := (sliceStackMapToScheme (X := (DM).stack) e).property (Over.mk u) q₀
    have h' := eq_of_heq h
    have ht : pt (yoneda.obj Y.scheme)
        (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op V⟩).toFunctor.obj w) =
        x.left := rfl
    have ht0 := (congrArg (fun z => pt (yoneda.obj Y.scheme)
      (((stableMapMarkedEvaluationOver Y T hT n β ρ j).left.app ⟨op V⟩).toFunctor.obj z))
      hq).trans ht
    have hpt := congrArg (pt (yoneda.obj Y.scheme) (T := (Over.mk u).left)) h'
    have hm := congrArg (fun a : Over.mk u ⟶ Y.over => a.left)
      (stableMapSliceMarkedEvaluation_obj Y n β j (Over.mk u) q₀)
    exact hm.symm.trans (hpt.symm.trans ht0)
  have hu : u = σ := by
    have h1 : (((DM).toStackOver.toBase.app ⟨op V⟩).toFunctor.obj w).down.as = u := by
      rw [← hq]
      rfl
    rw [h1] at hw
    exact hw
  have hu' : σ = u := hu.symm
  subst hu'
  let q' : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk σ)⟩ := q₀
  have hd := degreeStableMapProperty_degree q'.property
  have hs := degreeStableMapProperty_stable q'.property
  let _ := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hc := markedMapDegreeLocus_eq_univ_of_prop Y.scheme Y.structureMap n (Over.mk σ) q'.obj β hd
  refine ⟨q', ⟨⟨q'.obj, hs⟩, hc⟩, rfl, fun j => ?_, ⟨hq ▸ Iso.refl _⟩⟩
  have heval := degreeEvaluationOver_left Y n β (Over.mk σ) j q'
  rw [← Category.assoc, PrestableMap.marking_comp_map] at heval
  exact heval.symm.trans (he j)

end HodgeAtoms
