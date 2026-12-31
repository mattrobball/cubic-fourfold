module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.rank_disjoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.virtual_pullback_disjoint
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.unit_functor
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.quotient_points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.helpers
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

theorem exists_lift_of_cover_aux {M N : Type*} [Category* M] [Category* N]
    (p : M ⥤ Over (Spec (CommRingCat.of k)))
    (Yf H : LocallyDiscrete Schemeᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hH : ∀ T, IsGroupoid (H.obj ⟨op T⟩)) (t : Yf ⟶ H)
    (cY : Yf.CoGrothendieck ⥤ N) [cY.EssSurj]
    (cH : H.CoGrothendieck ⥤ M) [cH.Full]
    (hcH : cH ⋙ (p ⋙ Over.forget (Spec (CommRingCat.of k))) =
      Pseudofunctor.CoGrothendieck.forget H)
    (Φ' : N ⥤ M) (et : Pseudofunctor.CoGrothendieck.map t ⋙ cH ≅ cY ⋙ Φ')
    (Q : MorphismProperty Scheme) [Q.RespectsIso]
    (cover : ∀ y : M, ∃ (E : Over (Spec (CommRingCat.of k))) (π : E ⟶ p.obj y), Q π.left ∧
      ∀ (y' : M) (n : y' ⟶ y) (l : p.obj y' ⟶ E), l ≫ π = p.map n →
        ∃ z : N, Nonempty (y' ≅ Φ'.obj z))
    (T : Scheme) (b : H.obj ⟨op T⟩) :
    ∃ (W : Scheme) (g : W ⟶ T), Q g ∧
      ∃ y : Yf.obj ⟨op W⟩,
        Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅ (H.map g.op.toLoc).toFunctor.obj b) := by
  let x : H.CoGrothendieck := ⟨T, b⟩
  obtain ⟨E, π, hπ, hlift⟩ := cover (cH.obj x)
  have hU : (p.obj (cH.obj x)).left = T := Functor.congr_obj hcH x
  let g : E.left ⟶ T := π.left ≫ eqToHom hU
  let x' : H.CoGrothendieck := ⟨E.left, (H.map g.op.toLoc).toFunctor.obj b⟩
  let n₀ : x' ⟶ x := ⟨g, 𝟙 _⟩
  have hU' : (p.obj (cH.obj x')).left = E.left := Functor.congr_obj hcH x'
  have hn : (p.map (cH.map n₀)).left = eqToHom hU' ≫ g ≫ eqToHom hU.symm :=
    Functor.congr_hom hcH n₀
  have hn' : (p.map (cH.map n₀)).left = eqToHom hU' ≫ π.left := by
    rw [hn]
    simp [g]
  let l : p.obj (cH.obj x') ⟶ E := Over.homMk (eqToHom hU') (by
    rw [← Over.w (p.map (cH.map n₀)), hn', Category.assoc, Over.w π])
  obtain ⟨z, ⟨kk⟩⟩ := hlift (cH.obj x') (cH.map n₀) l (Over.OverMorphism.ext hn'.symm)
  let w := cY.objPreimage z
  let α : cH.obj ((Pseudofunctor.CoGrothendieck.map t).obj w) ≅ cH.obj x' :=
    et.app w ≪≫ Φ'.mapIso (cY.objObjPreimageIso z) ≪≫ kk.symm
  let m := cH.preimage (α.hom ≫ cH.map n₀)
  have hm : cH.map m = α.hom ≫ cH.map n₀ := cH.map_preimage _
  obtain ⟨a, c, ha, hc, h⟩ : ∃ (a : w.base ⟶ E.left) (c : (p.obj (cH.obj x)).left ⟶ T)
      (_ : IsIso a) (_ : IsIso c), m.base = a ≫ π.left ≫ c := by
    have h1 : (p.map (cH.map m)).left =
        eqToHom (Functor.congr_obj hcH ((Pseudofunctor.CoGrothendieck.map t).obj w)) ≫ m.base ≫
          eqToHom hU.symm := Functor.congr_hom hcH m
    have h : m.base =
        eqToHom (Functor.congr_obj hcH ((Pseudofunctor.CoGrothendieck.map t).obj w)).symm ≫
          (p.map (cH.map m)).left ≫ eqToHom hU := by
      rw [h1]
      simp
    have : IsIso (p.map α.hom).left :=
      inferInstanceAs (IsIso ((p ⋙ Over.forget (Spec (CommRingCat.of k))).map α.hom))
    refine ⟨eqToHom (Functor.congr_obj hcH ((Pseudofunctor.CoGrothendieck.map t).obj w)).symm ≫
      (p.map α.hom).left ≫ eqToHom hU', eqToHom hU, inferInstance, inferInstance, ?_⟩
    rw [h, hm, Functor.map_comp, Over.comp_left, hn']
    simp only [Category.assoc]
  have := hH w.base
  have : IsIso m.fiber := IsGroupoid.all_isIso _
  refine ⟨w.base, m.base, ?_, w.fiber, ⟨asIso m.fiber⟩⟩
  rw [h]
  exact (MorphismProperty.cancel_left_of_respectsIso Q _ _).2
    ((MorphismProperty.cancel_right_of_respectsIso Q _ _).2 hπ)

theorem exists_lift_of_et {X : AffineEquivariantDMStack k r}
    (ΦX : X.stack.val.CoGrothendieck ⥤ StackActionQuotientTotal Tgrp X.action)
    (hΦX : ΦX ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.stack.val ⋙ trivialTorsorFunctor Tgrp)
    (essX : ∀ (y : StackActionQuotientTotal Tgrp X.action) (U : Over (Spec (CommRingCat.of k)))
      (ζ : y.base ≅ (trivialTorsorFunctor Tgrp).obj U),
      ∃ (z : X.stack.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ ΦX.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦX z) ≫
          (trivialTorsorFunctor Tgrp).map (eqToHom hz) = ζ.hom)
    (t1 : StackInGroupoids.Hom (StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2).X
      (stackActionQuotient Tgrp X.stack X.action).X)
    (et1 : Pseudofunctor.CoGrothendieck.map t1 ⋙
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1 ⋙
          (stackActionQuotientSlicePresentation Tgrp X.stack X.action).2.val.functor) ≅
      sliceExtensionTotalComparison X.stack.val ⋙ ΦX)
    (T : Scheme)
    (b : (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (W : Scheme) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
      ∃ y : (StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2).X.toSchPseudofunctor.obj
          ⟨op W⟩,
        Nonempty ((t1.app ⟨op W⟩).toFunctor.obj y ≅
          ((stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.map
            g.op.toLoc).toFunctor.obj b) := by
  have := sliceExtensionTotalComparison_isEquivalence X.stack.val
  have := sliceExtensionTotalComparison_isEquivalence
    (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1
  obtain ⟨W, g, hg, y, hy⟩ := exists_lift_of_cover_aux
    (stackActionQuotientProjection Tgrp X.action)
    (sliceExtension X.stack.val)
    (sliceExtension (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1)
    (fun T => (stackActionQuotient Tgrp X.stack X.action).X.isGroupoid T)
    t1
    (sliceExtensionTotalComparison X.stack.val)
    (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1 ⋙
      (stackActionQuotientSlicePresentation Tgrp X.stack X.action).2.val.functor)
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1 ⋙
      · ⋙ Over.forget (Spec (CommRingCat.of k))) (stackActionQuotientSlicePresentation Tgrp X.stack X.action).2.property).trans
      (totalComparison_forget _))
    ΦX et1
    (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective : MorphismProperty Scheme)
    (fun y => by
      obtain ⟨E, π, hflat, hlfp, hsurj, h⟩ := exists_trivializing_cover Tgrp X.stack X.action y
      exact ⟨E, π, ⟨⟨hflat, hlfp⟩, hsurj⟩, fun y' n l hl => by
        obtain ⟨ζ⟩ := h y' n l hl
        obtain ⟨z, -, k, -⟩ := essX y' _ ζ
        exact ⟨z, ⟨k⟩⟩⟩)
    T b
  exact ⟨W, g, hg.1.1, hg.1.2, hg.2, y, hy⟩

theorem exists_unit_squares {F X Y : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action) (b : Y.action.action ⟶ X.action.action) :
    ∃ (kF : StackInGroupoids.Hom (StackOver.ofSlice F.stack.val F.stack.property.1 F.stack.property.2).X
        (stackActionQuotient Tgrp F.stack F.action).X)
      (kY : StackInGroupoids.Hom (StackOver.ofSlice Y.stack.val Y.stack.property.1 Y.stack.property.2).X
        (stackActionQuotient Tgrp Y.stack Y.action).X)
      (t1 t2 : StackInGroupoids.Hom (StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2).X
        (stackActionQuotient Tgrp X.stack X.action).X),
      IsTwoCartesian kF (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left
        (equivariantQuotientMap F X i) t1 ∧
      IsTwoCartesian kY (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action b).left
        (equivariantQuotientMap Y X b) t2 ∧
      stackPointsMap t1 = stackPointsMap t2 ∧
      Function.Surjective (stackPointsMap t1) := by
  obtain ⟨ΦX, hΦX, fullX, essX, H⟩ :=
    exists_equivariantUnitFunctor_natural_of_target X.action X.stack.property.1
  obtain ⟨ΦF, hΦF, NF, hNF, fullF, essF⟩ := H F.action F.stack.property.1 i
  obtain ⟨ΦY, hΦY, NY, hNY, fullY, essY⟩ := H Y.action Y.stack.property.1 b
  obtain ⟨kF, t1, eKF, etF, sqF, -, hetF⟩ := stackActionQuotientMap_isTwoCartesian_of_unitFunctors
    Tgrp F.stack X.stack F.action X.action i ΦF ΦX hΦF hΦX NF hNF fullF essF fullX
  obtain ⟨kY, t2, eKY, etY, sqY, -, hetY⟩ := stackActionQuotientMap_isTwoCartesian_of_unitFunctors
    Tgrp Y.stack X.stack Y.action X.action b ΦY ΦX hΦY hΦX NY hNY fullY essY fullX
  obtain ⟨kX, t0, -, -, hlast⟩ := stackActionQuotient_unit_isTwoCartesian_of_unitFunctor
    Tgrp X.stack X.action ΦX hΦX fullX essX
  have hiso_gen : ∀ (t : StackInGroupoids.Hom (StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2).X
        (stackActionQuotient Tgrp X.stack X.action).X)
      (et : Pseudofunctor.CoGrothendieck.map t ⋙
          (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1 ⋙
            (stackActionQuotientSlicePresentation Tgrp X.stack X.action).2.val.functor) ≅
        sliceExtensionTotalComparison X.stack.val ⋙ ΦX)
      (het : ∀ x, ∃ h, ((stackActionQuotientProjection Tgrp X.action ⋙
          Over.forget (Spec (CommRingCat.of k))).map (et.hom.app x)) = eqToHom h)
      (T : Scheme)
      (w : (StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2).X.toSchPseudofunctor.obj
        ⟨op T⟩),
      Nonempty ((t.app ⟨op T⟩).toFunctor.obj w ≅ (kX.app ⟨op T⟩).toFunctor.obj w) := by
    intro t et het T w
    obtain ⟨e₁, h₁⟩ := hlast T w
    let e₂ := et.app ⟨T, w⟩
    have := sliceExtensionTotalComparison_isEquivalence X.stack.val
    have := sliceExtensionTotalComparison_isEquivalence
      (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1
    let cP := sliceExtensionTotalComparison (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1 ⋙
      (stackActionQuotientSlicePresentation Tgrp X.stack X.action).2.val.functor
    let x : (sliceExtension (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1).CoGrothendieck :=
      ⟨T, (kX.app ⟨op T⟩).toFunctor.obj w⟩
    let z : (sliceExtension (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1).CoGrothendieck :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj w⟩
    let φ : x ≅ z := cP.preimageIso (e₁ ≪≫ e₂.symm)
    have hcP : cP ⋙ stackActionQuotientProjection Tgrp X.action ⋙ Over.forget (Spec (CommRingCat.of k)) =
        Pseudofunctor.CoGrothendieck.forget
          (sliceExtension (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1) :=
      (congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1 ⋙
        · ⋙ Over.forget (Spec (CommRingCat.of k))) (stackActionQuotientSlicePresentation Tgrp X.stack X.action).2.property).trans
        (totalComparison_forget _)
    let πD := stackActionQuotientProjection Tgrp X.action ⋙ Over.forget (Spec (CommRingCat.of k))
    have hφ : φ.hom.base = 𝟙 T := by
      have h := Functor.congr_hom hcP φ.hom
      have hmap : (cP ⋙ πD).map φ.hom = πD.map e₁.hom ≫ πD.map e₂.inv :=
        (congrArg πD.map (cP.map_preimage _)).trans (πD.map_comp _ _)
      obtain ⟨a₁, h₁'⟩ := h₁
      obtain ⟨a₂, h₂⟩ := het ⟨T, w⟩
      have h₂' : πD.map e₂.inv = eqToHom a₂.symm :=
        congrArg Iso.inv (show πD.mapIso e₂ = eqToIso a₂ from Iso.ext h₂)
      rw [hmap, h₁', h₂', eqToHom_trans] at h
      apply (cancel_epi (eqToHom (Functor.congr_obj hcP x))).1
      apply (cancel_mono (eqToHom (Functor.congr_obj hcP z).symm)).1
      refine (Category.assoc _ _ _).trans (h.symm.trans ?_)
      exact ((congrArg (· ≫ eqToHom _) (Category.comp_id _)).trans (eqToHom_trans _ _)).symm
    have := (stackActionQuotient Tgrp X.stack X.action).X.isGroupoid T
    have key : ∀ m : x ⟶ z, m.base = 𝟙 T →
        Nonempty ((kX.app ⟨op T⟩).toFunctor.obj w ≅ (t.app ⟨op T⟩).toFunctor.obj w) := by
      rintro ⟨b, m⟩ hb
      change b = 𝟙 T at hb
      subst hb
      exact ⟨asIso (C := (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.obj ⟨op T⟩)
        (m ≫ ((sliceExtension (stackActionQuotientSlicePresentation Tgrp X.stack X.action).1).mapId
          ⟨op T⟩).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj w))⟩
    exact (key φ.hom hφ).map Iso.symm
  refine ⟨kF, kY, t1, t2, sqF, sqY, ?_, ?_⟩
  · exact (stackPointsMap_eq_of_obj_iso t1 kX (hiso_gen t1 etF hetF)).trans
      (stackPointsMap_eq_of_obj_iso t2 kX (hiso_gen t2 etY hetY)).symm
  · intro w
    obtain ⟨⟨S, hS, b⟩, rfl⟩ := StackPoints.exists_rep w
    obtain ⟨W, g, -, -, hgsurj, y, ⟨eW⟩⟩ := exists_lift_of_et ΦX hΦX essX t1 etF S b
    obtain ⟨K₀, hK₀, ⟨eS⟩⟩ := hS
    obtain ⟨x₀, y₀, hxy⟩ := hK₀.exists_pair_ne
    have : Nontrivial K₀ := ⟨⟨x₀, y₀, hxy⟩⟩
    obtain ⟨M, hM⟩ := Ideal.exists_maximal K₀
    have := hM
    obtain ⟨tW, -⟩ := hgsurj.surj (eS.inv (⟨M, inferInstance⟩ : Spec (CommRingCat.of K₀)))
    refine ⟨StackPoints.ofObj y tW, ?_⟩
    rw [stackPointsMap_ofObj_eq, StackPoints.ofObj_eq_quot_mk, StackPoints.mk_eq_quot_mk]
    refine StackPoints.mk_eq_of_pullback_iso _ _ ⟨W.residueField tW, Field.toIsField _, ⟨Iso.refl _⟩⟩ (𝟙 _) ((W.fromSpecResidueField tW) ≫ g) ?_
    exact ((Cat.Hom.toNatIso ((stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.mapId
        ⟨op (Spec (W.residueField tW))⟩)).app _) ≪≫
      (((stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.map
        (W.fromSpecResidueField tW).op.toLoc).toFunctor.mapIso eW) ≪≫
      ((Cat.Hom.toNatIso ((stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor.mapComp
        g.op.toLoc (W.fromSpecResidueField tW).op.toLoc)).app b).symm

/-- The pullback given by a conormal surjection kills every class pushed forward from a closed
substack whose points are disjoint from those of the source. -/
theorem conormalSurjectionPullback_push_eq_zero_of_component {F X Y : AffineEquivariantDMStack k r}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) (s : ℕ)
    (hN : ∀ x, ∀ t : x.base, (N.pullback x).rank t = s)
    (b : Y.action.action ⟶ X.action.action)
    (hb : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action b).left)
    (hbp : IsProperMorphismDMStacks Y.isDM X.isDM
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action b))
    (hd : Disjoint
      (Set.range (stackPointsMap
        (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left))
      (Set.range (stackPointsMap
        (coherentActionUnderlyingMap Tgrp Y.stack Y.action X.stack X.action b).left)))
    (v : ℤ) (y : EquivariantChowGroup Y v) :
    conormalSurjectionPullback i hi q s hN v (equivariantChowPushforward Y X b hbp v y) = 0 := by
  by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton X v hX
    exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)
  by_cases hY : Nonempty (GeometricPoint Y.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton Y v hY
    rw [Subsingleton.elim y 0, map_zero, map_zero]
  by_cases hF : Nonempty (GeometricPoint F.toStackOver.X)
  swap
  · have := equivariantChowGroup_subsingleton F (v - (s : ℤ)) hF
    exact Subsingleton.elim _ _
  obtain ⟨c, hcX, hcF, hcY⟩ : ∃ c : ℕ, X.toStackOver.chowDimension - v < (c : ℤ) ∧
      F.toStackOver.chowDimension - (v - (s : ℤ)) < (c : ℤ) ∧
      Y.toStackOver.chowDimension - v < (c : ℤ) :=
    ⟨(max (max (X.toStackOver.chowDimension - v)
      (F.toStackOver.chowDimension - (v - (s : ℤ))))
      (Y.toStackOver.chowDimension - v) + 1).toNat,
      by omega, by omega, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : EdidinGrahamStablePair (K := k) r v X.toStackOver.chowDimension,
      a.codim = c := ⟨mkStandardStablePair v _ c hcX, rfl⟩
  subst ha
  let aY : EdidinGrahamStablePair (K := k) r v Y.toStackOver.chowDimension :=
    ⟨a.codim, hcY, a.pair, a.classifying, a.classifies⟩
  obtain ⟨G, hG⟩ := exists_isMixedConeEmbedding i hi q s hN v a hcF
  rw [conormalSurjectionPullback_eq_at i hi q s hN v hX hF a hcF G hG]
  refine movingPullbackAtMixedPair_eq_zero F X i _ s v hX hF a hcF G _ ?_
  have hMY := (Y.comparisons v).mixedDM aY
  have hMX := (X.comparisons v).mixedDM a
  have hm := (equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies Y.stack
    X.stack Y.action X.action Y.isDM X.isDM b).2.2.2.1 hMY hMX hbp
  have hev : equivariantChowEval X v hX a (equivariantChowPushforward Y X b hbp v y) =
      chowProperPushforward k (v + a.pair.dimension - r) hMY hMX _ hm
        (equivariantChowEval Y v hY aY y) := by
    rw [equivariantChowPushforward_atAnyStablePair Y X b hbp v hY hX aY hcX]
    exact equivariantChowPushforwardAtStablePair_eval Y X b hbp v hY hX aY hcX hMY hMX hm y
  refine (congrArg _ hev).trans ?_
  refine normalConeBundleVirtualPullback_push_eq_zero_of_disjoint G hMX hMY _ ?_ hm ?_ _ _
  · exact isClosedImmersion_mixedQuotientMap Y X b hb aY
  · intro pt y₀ e
    obtain ⟨eiso⟩ := e
    obtain ⟨kF, kY, t1, t2, sqF, sqY, ht12, hsurj⟩ := exists_unit_squares i b
    obtain ⟨φ⟩ := nonempty_hom_of_mixed_cells
      (stackActionMixedQuotientMapAlong Tgrp F.stack F.action a.classifying X.stack X.action i).left
      (Pseudofunctor.StrongTrans.id _)
      (stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action a.classifying X.stack X.action b).left
      (TauCeti.Stack.twoFiberProduct.fst (stackActionQuotientForget Tgrp F.stack F.action).left
        a.classifying.left)
      (TauCeti.Stack.twoFiberProduct.fst (stackActionQuotientForget Tgrp X.stack X.action).left
        a.classifying.left)
      (TauCeti.Stack.twoFiberProduct.fst (stackActionQuotientForget Tgrp X.stack X.action).left
        a.classifying.left)
      (TauCeti.Stack.twoFiberProduct.fst (stackActionQuotientForget Tgrp Y.stack Y.action).left
        a.classifying.left)
      (equivariantQuotientMap F X i) (Pseudofunctor.StrongTrans.id _)
      (equivariantQuotientMap Y X b) (equivariantQuotientMap Y X b)
      (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp F.stack F.action a.classifying
        X.stack X.action i).twoCell
      ⟨eqToIso (vcomp_id_eq_id_vcomp _).symm⟩
      (stackActionMixedQuotientMapAlong_isTwoCartesian Tgrp Y.stack Y.action a.classifying
        X.stack X.action b).twoCell
      ⟨eqToIso ((vcomp_id_eq_id_vcomp _).trans (Category.id_comp (obj := StackInGroupoids.{0}) _))⟩
      (Spec (CommRingCat.of pt.K))
      (by constructor; intro X₀ Y₀ f; exact ⟨f, rfl⟩)
      ((pt.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
        ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩)
      y₀ ⟨eiso.symm⟩
    set f_q := StackPoints.ofObj
      (((TauCeti.Stack.twoFiberProduct.fst (stackActionQuotientForget Tgrp F.stack F.action).left
        a.classifying.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
        ((pt.point.app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of pt.K))⟩⟩)) default with hf_q
    set y_q := StackPoints.ofObj
      (((TauCeti.Stack.twoFiberProduct.fst (stackActionQuotientForget Tgrp Y.stack Y.action).left
        a.classifying.left).app ⟨op (Spec (CommRingCat.of pt.K))⟩).toFunctor.obj y₀) default with hy_q
    have hpt : stackPointsMap (equivariantQuotientMap F X i) f_q =
        stackPointsMap (equivariantQuotientMap Y X b) y_q := by
      rw [hf_q, hy_q, stackPointsMap_ofObj_eq, stackPointsMap_ofObj_eq]
      exact ofObj_eq_of_iso (asIso φ) default
    obtain ⟨x, hx⟩ := hsurj (stackPointsMap (equivariantQuotientMap F X i) f_q)
    have hxF := mem_range_stackPointsMap_of_isTwoCartesian sqF f_q x hx.symm
    have hxY := mem_range_stackPointsMap_of_isTwoCartesian sqY y_q x (by
      rw [← hpt, ← hx, ht12])
    exact (Set.disjoint_left.mp hd hxF) hxY

end HodgeAtoms
