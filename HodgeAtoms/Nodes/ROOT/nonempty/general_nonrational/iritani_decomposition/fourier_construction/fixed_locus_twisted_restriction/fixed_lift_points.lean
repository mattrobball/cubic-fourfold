module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.stage_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.chart_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_dm_stack_to_stack_over_is_locally_of_finite_type_stack
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_aut_scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.labelled_power
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_automorphism_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.split_torus_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct_evaluation_equivariant
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.seidel_label_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_restrict
public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (hT : IsSplitTorusOver T)
  (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))

/-- A family of stable maps over a reduced scheme of finite type lifts to the fixed stack when each
of its members is, up to isomorphism, the only stable map with its marked values moved by an element
of the torus. -/
@[blueprint "HodgeAtoms.stableMapFixed_lift_of_points"]
theorem stableMapFixed_lift_of_points (U : Over S) [IsReduced U.left] [LocallyOfFiniteType U.hom] :
    let Ms := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let ev := fun m : Fin n => (stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m).left
    ∀ z : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op U.left⟩,
      ((Ms.toStackOver.toBase.app ⟨op U.left⟩).toFunctor.obj z).down.as = U.hom →
      (∀ (x : 𝟙_ (Over S) ⟶ U) (t : 𝟙_ (Over S) ⟶ (T).X)
        (v : Ms.toStackOver.X.toSchPseudofunctor.obj ⟨op S⟩),
        ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj v).down.as = 𝟙 S →
        (∀ m, (((ev m).app ⟨op S⟩).toFunctor.obj v).down.as =
          x.left ≫ (((ev m).app ⟨op U.left⟩).toFunctor.obj z).down.as ≫
            ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left) →
        Nonempty (v ≅ (Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z)) →
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ R : ReparametrizedHomotopyFixedData Ms.stack Ms.action,
      ∃ w : R.stackOver.X.toSchPseudofunctor.obj ⟨op U.left⟩,
        Nonempty ((R.toOriginalOver.left.app ⟨op U.left⟩).toFunctor.obj w ≅ z) := by
  intro Ms ev z hz hyp R
  rename_i U _ _
  classical
  letI := (torusReparametrizations_isFiltered hT).1
  have hClosed : Stack.IsClosedImmersion R.toOriginalOver.left :=
    stableMapFixedStack_closedImmersion 1 Y n β R
  -- The chart given by `z`.
  let t : StackInGroupoids.Hom (schemeStack U.left)
      (StackOver.ofSlice Ms.stack.val Ms.stack.property.1 Ms.stack.property.2).X :=
    pointTrans _ U.left z
  obtain ⟨P, hP⟩ := hClosed.2.2 U.left t
  obtain ⟨W, k, r, hp⟩ := hP.rep (yoneda.map (𝟙 U.left))
  haveI hPimm : IsClosedImmersion k := hP.property _ r k hp
  -- Step 2: every complex point of `U` lifts to the fixed stack.
  have hpoint : ∀ (x : 𝟙_ (Over S) ⟶ U),
      ∃ w : R.stackOver.X.toSchPseudofunctor.obj ⟨op S⟩,
        Nonempty ((R.toOriginalOver.left.app ⟨op S⟩).toFunctor.obj w ≅
          (Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z) := by
    intro x
    -- slice object of the pulled-back family
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Ms.stack.val.obj ⟨op (Over.mk (𝟙 S))⟩,
        (inclFibre (F := Ms.stack.val) S (𝟙 S)).obj x₀ =
          (Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z := by
      obtain ⟨g, q, hq⟩ := exists_inclFibre_obj_eq
        ((Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z)
      have hg : g = 𝟙 S := by
        have h1 := congrArg (fun a => ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj a).down.as) hq
        have hL : ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj
            ((inclFibre (F := Ms.stack.val) S g).obj q)).down.as = g := rfl
        have hR : ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj
            ((Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z)).down.as =
            𝟙 S := by
          have hnat := (Cat.Hom.toNatIso (Ms.toStackOver.toBase.naturality x.left.op.toLoc)).app z
          have h2 : ((Ms.toStackOver.toBase.app ⟨op S⟩).toFunctor.obj
              ((Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z)).down.as =
              x.left ≫ U.hom :=
            (Discrete.eq_of_hom hnat.hom).trans (congrArg (x.left ≫ ·) hz)
          rw [h2]
          exact x.w
        exact hL.symm.trans (h1.trans hR)
      subst hg
      exact ⟨q, hq⟩
    -- labelled-power stage lift of the slice object
    obtain ⟨i, y, hy⟩ : ∃ (i : TorusReparametrizations T)
        (y : HomotopyFixedFiber i.overTarget Ms.action (Over.mk (𝟙 S))),
        Nonempty ((HomotopyFixedFiber.evaluateToFiber i.overTarget Ms.action
          (Over.mk (𝟙 S))).obj y ≅ x₀) := by
      apply seidelPointStage hT Ms.stack Ms.action Ms.isDM x₀
      intro x' i t y
      let W := Over.mk (𝟙 S)
      let J := inclFibre (F := Ms.stack.val) S (𝟙 S)
      let b := singleObjSectionLabel (P := yonedaGrp.obj T) (op W) t
      let v : Ms.stack.val.obj ⟨op W⟩ := (Ms.action.action.map b.toLoc).toFunctor.obj y.fiber
      let j : J.obj x' ≅ (Ms.toStackOver.X.toSchPseudofunctor.map x.left.op.toLoc).toFunctor.obj z :=
        J.mapIso i ≪≫ eqToIso hx₀
      have hh (m : Fin n) (u : Ms.stack.val.obj ⟨op W⟩) :
          (((ev m).app ⟨op S⟩).toFunctor.obj (J.obj u)).down.as =
            (degreeEvaluationOver Y n β W m u).left :=
        congrArg (fun a : ULift.{1} (Discrete (S ⟶ Y.scheme)) => a.down.as)
          (eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β (𝟙 T) m W u))
      obtain ⟨k⟩ := hyp x t (J.obj v) rfl (by
        intro m
        have hj := (hh m x').symm.trans ((stackMapToScheme_iso (ev m) j).trans
          (stackMapToScheme_restrict (ev m) x.left z))
        refine (hh m v).trans ((seidelLabelEvaluation Y hT n β x' t m).trans ?_)
        rw [hj,Category.assoc])
      exact ⟨J.preimageIso (k ≪≫ j.symm)⟩
    -- pass the stage lift to the colimit presentation `R`
    have hess : ((R.stages.forget.leg i).hom.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.essImage x₀ := by
      rw [R.stages.forget_essImage]
      exact ⟨y, hy⟩
    obtain ⟨s, hs⟩ := hess
    obtain ⟨wS, ⟨hwS⟩⟩ := (R.stages.stage_lift_iff i (𝟙 S) x₀).mpr ⟨s, hs⟩
    refine ⟨(R.stageToColimitOver i).left.app ⟨op S⟩ |>.toFunctor.obj wS, ⟨?_⟩⟩
    let e := Classical.choice (R.stageEvaluationIso i)
    let θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0, 1}
      (⟨op S⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)).toPrelaxFunctor.map₂Iso e
    exact (Cat.Hom.toNatIso θ).app wS ≪≫ hwS ≪≫ eqToIso hx₀
  -- Step 3: the represented closed pullback is surjective, hence an isomorphism.
  have hrange : IsClosed (Set.range k) := hPimm.isClosedEmbedding.isClosed_range
  haveI : JacobsonSpace U.left := LocallyOfFiniteType.jacobsonSpace U.hom
  have hsurj : Surjective k := by
    have hsub : closure (closedPoints U.left) ⊆ Set.range k := by
      refine closure_minimal ?_ hrange
      intro y hy
      have hmem : (pointOfClosedPoint U.hom y hy) default ∈ Set.range k := by
        rw [P.mem_range_iff_lift hp (pointOfClosedPoint U.hom y hy)]
        obtain ⟨wS, ⟨hwS⟩⟩ := hpoint (Over.homMk (pointOfClosedPoint U.hom y hy)
          (show pointOfClosedPoint U.hom y hy ≫ U.hom = (𝟙_ (Over S)).hom from
            pointOfClosedPoint_comp U.hom y hy))
        exact ⟨wS, ⟨hwS ≪≫ eqToIso (by rw [Category.comp_id]; rfl : (t.app ⟨op S⟩).toFunctor.obj
          ⟨⟨pointOfClosedPoint U.hom y hy ≫ 𝟙 U.left⟩⟩ =
            (Ms.toStackOver.X.toSchPseudofunctor.map
              (pointOfClosedPoint U.hom y hy).op.toLoc).toFunctor.obj z).symm⟩⟩
      rwa [pointOfClosedPoint_apply] at hmem
    rw [closure_closedPoints] at hsub
    exact (AlgebraicGeometry.surjective_iff k).mpr
      (Set.range_eq_univ.mp (Set.eq_univ_of_univ_subset hsub))
  haveI : IsIso k := AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective k
  obtain ⟨w, ⟨hw⟩⟩ := (P.exists_lift_iff hp (𝟙 U.left)).mp ⟨inv k, IsIso.inv_hom_id k⟩
  refine ⟨w, ⟨hw ≪≫ ?_⟩⟩
  have heq : (t.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left ≫ 𝟙 U.left⟩⟩ =
      (Ms.toStackOver.X.toSchPseudofunctor.map (𝟙 U.left).op.toLoc).toFunctor.obj z := by
    rw [Category.comp_id]; rfl
  rw [heq]
  exact (Cat.Hom.toNatIso (Ms.toStackOver.X.toSchPseudofunctor.mapId ⟨op U.left⟩)).app z

end HodgeAtoms
