module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stack_connected_component_chow_decomposition.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.chow_sum
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_inverse_partition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Equivariant inclusions of all connected components yield a clopen partition of the quotient, with pieces given by the essential images of the quotient maps. -/
theorem componentQuotientPartition {I : Type} (F : AffineEquivariantDMStack k r)
    (e : I ≃ ConnectedComponents (StackPoints F.toStackOver.X))
    (Z : I → AffineEquivariantDMStack k r) (f : ∀ s, (Z s).action.action ⟶ F.action.action)
    (h : ∀ s, IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)).left (e s)) :
    ∃ part : ConePresentationPartition (stackActionQuotient Tgrp F.stack F.action) I,
      ∀ (s : I) (T : Scheme.{0})
        (x : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ w, Nonempty (((equivariantQuotientMap (Z s) F (f s)).app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
          (part.piece s).objects.prop ⟨op T⟩ x := by
  classical
  let Y := stackActionQuotient Tgrp F.stack F.action
  let q := fun s => stackActionQuotientMap Tgrp (Z s).stack F.stack (Z s).action F.action (f s)
  have hc : ∀ s, IsClosedImmersion (q s).left := fun s =>
    isClosedImmersion_equivariantQuotientMap (f s) (isStackConnectedComponentInclusion_isClosedImmersion (h s))
  choose W l hl he hm using fun s => closedSubstack_of_stackClosedImmersion (q s) (hc s)
  have ho : ∀ s, representableOpenImmersion _ _ ((W s).inclusionOver Y).left := by
    intro s
    apply (representableOpenImmersion_iff _).mpr
    exact isRepresentableWith_of_equiv_precomp (l s).left
      (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff (l s).left).mp (hl s) b.as.unop)
      (eqToIso (congrArg Over.Hom.left (he s)))
      ((representableOpenImmersion_iff _).mp
        (representableOpenImmersion_equivariantQuotientMap (f s) (isStackConnectedComponentInclusion_open (h s))))
  have hR : ∀ s, Set.range (points_map_continuous ((W s).inclusionOver Y).left).choose =
      Set.range (stackPointsMap (q s).left) := by
    intro s
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      induction w using Quot.ind with
      | mk a =>
        obtain ⟨z, ⟨i⟩⟩ := (hm s a.S a.x.obj).mp a.x.property
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, z⟩, ?_⟩
        have hi := StackPoints.mk_eq_of_pullback_iso (X := Y.X) a.isSpecOfField a.isSpecOfField
          a.isSpecOfField (𝟙 a.S) (𝟙 a.S) ((Y.X.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso i)
        rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at hi
        exact (stackPointsMap_mk (q s).left a.S a.isSpecOfField z).trans
          (hi.trans (pointsMap_mk ((W s).inclusionOver Y).left a.S a.isSpecOfField a.x).symm)
    · rintro ⟨w, rfl⟩
      induction w using Quot.ind with
      | mk a =>
        let z := ((q s).left.app ⟨op a.S⟩).toFunctor.obj a.x
        have hz := (hm s a.S z).mpr ⟨a.x, ⟨Iso.refl _⟩⟩
        exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨z, hz⟩⟩,
          (pointsMap_mk ((W s).inclusionOver Y).left a.S a.isSpecOfField ⟨z, hz⟩).trans
            (stackPointsMap_mk (q s).left a.S a.isSpecOfField a.x).symm⟩
  have := splitTorus_smooth (k := k) r
  obtain ⟨t, ht, H⟩ := exists_quotient_points_cartesian Tgrp F.stack F.action
  have mem : ∀ (s : I) (x : StackPoints F.toStackOver.X),
      t x ∈ Set.range (points_map_continuous ((W s).inclusionOver Y).left).choose ↔
        ConnectedComponents.mk x = e s := by
    intro s x
    rw [hR]
    obtain ⟨u, -, ⟨a, b, sq, hb⟩, hcomm⟩ := H (Z s).stack (Z s).action (Z s).isDM.1 (f s)
    have hr := isStackConnectedComponentInclusion_range_eq (h s)
    constructor
    · rintro ⟨y, hy⟩
      have hx := mem_range_stackPointsMap_of_isTwoCartesian sq y x (hy.trans (congrFun hb x).symm)
      exact (Set.ext_iff.mp hr x).mp hx
    · intro hx
      obtain ⟨y, hy⟩ := (Set.ext_iff.mp hr x).mpr hx
      exact ⟨u y, (hcomm y).trans (congrArg t hy)⟩
  refine ⟨⟨W, ho, ?_, ?_⟩, fun s T x => (hm s T x).symm⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x
    obtain ⟨y, rfl⟩ := ht F.isDM.1 x
    exact fun hi hj => hij (e.injective (((mem i y).mp hi).symm.trans ((mem j y).mp hj)))
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, rfl⟩ := ht F.isDM.1 x
    exact Set.mem_iUnion.mpr ⟨_, (mem _ y).mpr (e.apply_symm_apply _).symm⟩

/-- A class whose restrictions at common stable pairs agree with the classes on each component is the sum of their proper pushforwards. -/
theorem equivariantChow_eq_sum_components (F : AffineEquivariantDMStack k r)
    [Fintype (ConnectedComponents (StackPoints F.toStackOver.X))]
    (Z : ConnectedComponents (StackPoints F.toStackOver.X) → AffineEquivariantDMStack k r)
    (f : ∀ s, (Z s).action.action ⟶ F.action.action)
    (h : ∀ s, IsStackConnectedComponentInclusion
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)).left s)
    (hf : ∀ s, IsProperMorphismDMStacks (Z s).isDM F.isDM
      (coherentActionUnderlyingMap Tgrp (Z s).stack (Z s).action F.stack F.action (f s)))
    (i : ℤ) (x : EquivariantChowGroup F i) (y : ∀ s, EquivariantChowGroup (Z s) i) :
    ∀ (_hres : ∀ (a : EdidinGrahamStablePair (K := k) r i F.toStackOver.chowDimension)
        (s : ConnectedComponents (StackPoints F.toStackOver.X)) (hs : (Z s).toStackOver.chowDimension - i < (a.codim : ℤ)),
        let b : EdidinGrahamStablePair (K := k) r i (Z s).toStackOver.chowDimension :=
          ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
        let m := stackActionMixedQuotientMapAlong Tgrp (Z s).stack (Z s).action a.classifying
          F.stack F.action (f s)
        ∀ hi : representableOpenImmersion _ _ m.left,
          openChowRestriction (((Z s).comparisons i).mixedDM b) ((F.comparisons i).mixedDM a)
            m hi _ (x.val a) = (y s).val b),
      x = ∑ s, equivariantChowPushforward (Z s) F (f s) (hf s) i (y s) := by
  intro hres
  classical
  by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
  case neg => exact (equivariantChowGroup_subsingleton F i hF).elim _ _
  have hZ : ∀ s, Nonempty (GeometricPoint (Z s).toStackOver.X) := by
    intro s
    by_contra hn
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
    obtain ⟨v, hv⟩ := ConnectedComponents.surjective_coe s
    obtain ⟨w, -⟩ := (Set.ext_iff.mp (isStackConnectedComponentInclusion_range_eq (h s)) v).mpr hv
    exact this.false w
  let e := (Fintype.equivFin (ConnectedComponents (StackPoints F.toStackOver.X))).symm
  refine Eq.trans ?_ (Equiv.sum_comp e
    (fun s => equivariantChowPushforward (Z s) F (f s) (hf s) i (y s)))
  obtain ⟨part, hpart⟩ := componentQuotientPartition F e (Z ∘ e) (fun s => f (e s))
    (fun s => h (e s))
  refine equivariantChow_eq_sum_open F (Z ∘ e) (fun s => f (e s)) (fun s => hf (e s))
    (fun s => isStackConnectedComponentInclusion_open (h (e s))) hF (fun s => hZ (e s))
    i x (fun s => y (e s)) ?_ (fun a s => hres a (e s))
  intro a
  let p := a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)
  obtain ⟨A, _, hA, _⟩ := forgettingInversePartition p part
  refine ⟨A, ?_⟩
  intro s T x
  rw [hA s]
  refine Iff.trans ?_ ((hpart s T ((p.left.app ⟨op T⟩).toFunctor.obj x)).trans
    (ClosedSubstack.mem_inverseImage_iff (part.piece s) p.left ⟨op T⟩ x).symm)
  let q := equivariantQuotientMap (Z (e s)) F (f (e s))
  let uZ := (a.toQuotient (stackActionQuotientForget Tgrp (Z (e s)).stack (Z (e s)).action)).left
  let m := (stackActionMixedQuotientMapAlong Tgrp (Z (e s)).stack (Z (e s)).action a.classifying
    F.stack F.action (f (e s))).left
  have hsq := mixedQuotientMap_isTwoCartesian (Z (e s)) F (f (e s)) a
  constructor
  · rintro ⟨w, ⟨e⟩⟩
    obtain ⟨cell, _⟩ := hsq.exists_lift_isEquivalence
    exact ⟨(uZ.app ⟨op T⟩).toFunctor.obj w,
      ⟨TauCeti.Stack.twoFiberProduct.liftIso.{1, 0} q p.left uZ m cell ⟨op T⟩ w ≪≫
        (p.left.app ⟨op T⟩).toFunctor.mapIso e⟩⟩
  · rintro ⟨w, ⟨e⟩⟩
    obtain ⟨z, _, hz⟩ := exists_lift_of_isTwoCartesian hsq T w x e
    exact ⟨z, hz⟩

end HodgeAtoms.Stack
