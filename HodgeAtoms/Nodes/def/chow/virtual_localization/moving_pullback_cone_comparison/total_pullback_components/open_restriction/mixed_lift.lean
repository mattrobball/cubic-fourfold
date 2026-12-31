module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.chow_splitting
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.image
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.open_complement_pullback.fully_faithful_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.rank_disjoint
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

universe u

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Let `j : Z ⟶ F` be equivariant such that `N` has rank `s` on `Z`. At a good pair at which the map
of mixed spaces of `j` is an open immersion, it factors through the mixed space of the rank-`s` locus
`L` by an open immersion, and the mixed space of `Z` is its own base change from `L`. -/
theorem exists_mixed_lift_rankLocus {F Z : AffineEquivariantDMStack k r}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X} {s : ℕ}
    (L : EquivariantRankLocus F N s) (j : Z.action.action ⟶ F.action.action)
    (hs : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
      (equivariantQuotientMap Z F j) N).pullback x).rank t = s)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    let MZ := a.mixed (stackActionQuotientForget Tgrp Z.stack Z.action)
    let ML := a.mixed (stackActionQuotientForget Tgrp L.locus.stack L.locus.action)
    let m := stackActionMixedQuotientMapAlong Tgrp Z.stack Z.action a.classifying F.stack F.action j
    let mL := stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
      F.stack F.action L.inclusion
    ∀ _hm : representableOpenImmersion _ _ m.left,
    ∃ j' : StackOver.Hom MZ ML,
      representableOpenImmersion ML.X.toSchPseudofunctor MZ.X.toSchPseudofunctor j'.left ∧
      Nonempty (@Iso (MZ.X.toSchPseudofunctor ⟶ _) Pseudofunctor.StrongTrans.homCategory
        (j'.left.vcomp mL.left) m.left) ∧
      IsTwoCartesian j'.left (𝟙 (StackOver.toOver MZ) : StackOver.Hom MZ MZ).left mL.left m.left := by
  intro MZ ML m mL hm
  have hmL : IsClosedImmersion mL.left :=
    isClosedImmersion_mixedQuotientMap L.locus F L.inclusion L.isClosed a
  obtain ⟨j', ⟨c⟩⟩ := exists_factor_closedImmersion mL hmL m (fun S x => by
    refine (L.mixed_mem_iff a S _).mpr fun t => ?_
    obtain ⟨e⟩ := nonempty_iso_of_nonempty_cell (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp
      Z.stack Z.action a.classifying F.stack F.action j).twoCell S x
    exact (stackFiniteLocallyFree_rank_hom N ((Pseudofunctor.CoGrothendieck.ι
      (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor S).map e.hom) t).trans
      (hs ⟨S, ((a.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left.app
        ⟨op S⟩).toFunctor.obj x⟩ _))
  have hmf := fun S => isClosedImmersion_fibrewise_fullyFaithful mL.left hmL S
  have hsq : IsTwoCartesian j'.left (𝟙 (StackOver.toOver MZ) : StackOver.Hom MZ MZ).left mL.left
      m.left :=
    isTwoCartesian_of_lift_isEquivalence _ _ _ _
      (c ≪≫ (λ_ (show MZ.X.toSchPseudofunctor ⟶ _ from m.left)).symm) (fun b =>
        isEquivalence_lift_app_of_snd _ _ _ _ _ ⟨b⟩
          (inferInstanceAs (𝟭 (MZ.X.toSchPseudofunctor.obj ⟨b⟩)).Full)
          (inferInstanceAs (𝟭 (MZ.X.toSchPseudofunctor.obj ⟨b⟩)).Faithful)
          (hmf b.unop).2 (hmf b.unop).1 (fun x y _ => ⟨y, ⟨Iso.refl _⟩⟩))
  exact ⟨j', representableOpenImmersion_of_twoCartesian hsq hm, ⟨c⟩, hsq⟩

/-- If `N` has rank `s` on `Z` and `Z` has a geometric point, then so does the rank-`s` locus. -/
theorem nonempty_rankLocus_of_rank_eq {F Z : AffineEquivariantDMStack k r}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X) {s : ℕ}
    (j : Z.action.action ⟶ F.action.action)
    (hs : ∀ x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback
      (equivariantQuotientMap Z F j) N).pullback x).rank t = s)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) :
    Nonempty (GeometricPoint (equivariantRankLocus F N s).locus.toStackOver.X) := by
  obtain ⟨p⟩ := hZ
  let _ := p.instField
  let S := Spec (CommRingCat.of p.K)
  let x : (stackActionQuotient Tgrp Z.stack Z.action).X.toSchPseudofunctor.CoGrothendieck :=
    ⟨S, ((stackActionQuotientAtlasMap Tgrp Z.stack Z.action).left.app ⟨op S⟩).toFunctor.obj
      ((p.point.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)⟩
  let t : S := IsLocalRing.closedPoint p.K
  have h := quotient_rank_mem_support F N
    ((Pseudofunctor.CoGrothendieck.map (equivariantQuotientMap Z F j)).obj x) t
  have hr : (N.pullback ((Pseudofunctor.CoGrothendieck.map (equivariantQuotientMap Z F j)).obj
      x)).rank t = s := hs x t
  rwa [hr] at h

end HodgeAtoms.Stack
