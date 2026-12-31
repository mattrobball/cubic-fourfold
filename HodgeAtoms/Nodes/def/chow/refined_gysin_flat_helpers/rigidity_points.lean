module

public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_presheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-!
# Rigidity of maps to a separated target along a schematically dense part

Two maps to an algebraic space that is separated over a scheme agree if they agree on a
schematically dense part. For a representable and separated map of stacks it follows that an arrow
between the images of two objects lifts, if it lifts on a schematically dense part.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Two maps from a scheme to a presheaf that is separated over a scheme agree if they agree on a
schematically dense part and over the base. -/
theorem eq_of_isSeparatedHom_of_isSchemeTheoreticallyDominant {F : SchemePresheaf.{u}}
    {W T : Scheme.{u}} (q : F ⟶ yoneda.obj T) (hq : IsSeparatedHom q) (u₁ u₂ : yoneda.obj T ⟶ F)
    (h : u₁ ≫ q = u₂ ≫ q) (d : W ⟶ T) [IsSchemeTheoreticallyDominant d]
    (hd : yoneda.map d ≫ u₁ = yoneda.map d ≫ u₂) : u₁ = u₂ := by
  obtain ⟨Z, c, e, hc, he⟩ := exists_scheme_of_presheaf_closedImmersion
    (isClosedImmersion_equalizer_ι_of_isSeparatedHom q hq u₁ u₂ h)
  let w : W ⟶ Z := yoneda.preimage (equalizer.lift (yoneda.map d) hd ≫ e.inv)
  have hw : w ≫ c = d := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, ← he, Category.assoc, e.inv_hom_id_assoc,
      equalizer.lift_ι]
  have hker : c.ker = ⊥ := by
    refine le_bot_iff.mp ((Scheme.Hom.le_ker_comp w c).trans ?_)
    rw [hw, d.ker_eq_bot]
  have hiso : IsIso c := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  rw [← cancel_epi (yoneda.map c), ← he, Category.assoc, Category.assoc, equalizer.condition]

/-- Let `F : P ⟶ Q` be a representable and separated map of stacks, and let `x` and `y` be objects
of `P` over a scheme `T`. An arrow between their images lifts to an arrow from `x` to `y` if it does
so on a schematically dense part of `T`. -/
theorem exists_map_eq_of_isSchemeTheoreticallyDominant {P Q : StackInGroupoids.{u}}
    (F : StackInGroupoids.Hom P Q) (hF : IsRepresentableWith IsSeparatedHom F) {W T : Scheme.{u}}
    (d : W ⟶ T) [IsSchemeTheoreticallyDominant d] (x y : P.toSchPseudofunctor.obj ⟨op T⟩)
    (σ : (F.app ⟨op T⟩).toFunctor.obj x ⟶ (F.app ⟨op T⟩).toFunctor.obj y)
    (τ : (P.toSchPseudofunctor.map d.op.toLoc).toFunctor.obj x ⟶
      (P.toSchPseudofunctor.map d.op.toLoc).toFunctor.obj y)
    (h : (F.app ⟨op W⟩).toFunctor.map τ ≫ (F.naturality d.op.toLoc).hom.toNatTrans.app y =
      (F.naturality d.op.toLoc).hom.toNatTrans.app x ≫
        (Q.toSchPseudofunctor.map d.op.toLoc).toFunctor.map σ) :
    ∃ θ : x ⟶ y, (F.app ⟨op T⟩).toFunctor.map θ = σ := by
  have := P.isGroupoid
  have := Q.isGroupoid
  let E := Pseudofunctor.yonedaEquiv.{u + 1} Q.toSchPseudofunctor T
  let v := E.inverse.obj ((F.app ⟨op T⟩).toFunctor.obj y)
  obtain ⟨R, hR⟩ := ((isRepresentableWith_iff _).1 hF).2.2 T v
  let i : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (op T)).symm (𝟙 T)
  let ε : (Pseudofunctor.StrongTrans.app v ⟨op T⟩).toFunctor.obj i ≅
      (F.app ⟨op T⟩).toFunctor.obj y := E.counitIso.app ((F.app ⟨op T⟩).toFunctor.obj y)
  let c : CategoricalPullback (F.app ⟨op T⟩).toFunctor
      (Pseudofunctor.StrongTrans.app v ⟨op T⟩).toFunctor := ⟨x, i, asIso σ ≪≫ ε.symm⟩
  let c' : CategoricalPullback (F.app ⟨op T⟩).toFunctor
      (Pseudofunctor.StrongTrans.app v ⟨op T⟩).toFunctor := ⟨y, i, ε.symm⟩
  have hdense : R.space.map d.op (R.pointOf (b := op T) c) =
      R.space.map d.op (R.pointOf (b := op T) c') := by
    rw [← R.pointOf_restrict, ← R.pointOf_restrict, R.pointOf_eq_iff]
    refine ⟨CategoricalPullback.mkIso (asIso τ) (Iso.refl _) ?_⟩
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id,
      TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom,
      TauCeti.Stack.twoFiberProduct.mapIso_hom]
    change (F.app ⟨op W⟩).toFunctor.map τ ≫ (F.naturality d.op.toLoc).hom.toNatTrans.app y ≫
        (Q.toSchPseudofunctor.map d.op.toLoc).toFunctor.map ε.inv ≫ _ =
      (F.naturality d.op.toLoc).hom.toNatTrans.app x ≫
        (Q.toSchPseudofunctor.map d.op.toLoc).toFunctor.map (σ ≫ ε.inv) ≫ _
    rw [reassoc_of% h, Functor.map_comp, Category.assoc]
  have hpt : R.pointOf (b := op T) c = R.pointOf (b := op T) c' := by
    apply yonedaEquiv.symm.injective
    refine eq_of_isSeparatedHom_of_isSchemeTheoreticallyDominant R.toBase hR _ _ ?_ d ?_
    · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right,
        R.toBase_pointOf, R.toBase_pointOf]
    · rw [yonedaEquiv_symm_naturality_left, yonedaEquiv_symm_naturality_left, hdense]
  obtain ⟨m⟩ := R.pointOf_eq_iff.mp hpt
  have hs : m.hom.snd = 𝟙 i := Discrete.hom_eq
  refine ⟨m.hom.fst, (cancel_mono ε.inv).mp ?_⟩
  refine m.hom.w.trans ?_
  rw [hs, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end HodgeAtoms.Stack
