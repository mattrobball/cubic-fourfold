module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.universal_fibre_chart
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-! # An étale chart of a 2-fibre product from a universal map -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A map from a scheme to the target of an equivalence of stacks lifts to its source. -/
theorem exists_lift_of_isFiberwiseEquiv {X Y : StackInGroupoids.{u}}
    (Θ : StackInGroupoids.Hom X Y) (hΘ : Θ.IsFiberwiseEquiv) (V : Scheme.{u})
    (L : StackInGroupoids.Hom (schemeStack V) Y) :
    ∃ L' : StackInGroupoids.Hom (schemeStack V) X,
      Nonempty (@Iso ((schemeStack V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _
        (L'.vcomp Θ) L) := by
  have h : (Θ.app ⟨op V⟩).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Θ).mp hΘ V
  let y := (StackInGroupoids.yonedaEquiv V Y).functor.obj L
  let x := (Θ.app ⟨op V⟩).toFunctor.objPreimage y
  let L' := (StackInGroupoids.yonedaEquiv V X).inverse.obj x
  let i : (StackInGroupoids.yonedaEquiv V Y).functor.obj (L'.vcomp Θ) ≅ y :=
    (Θ.app ⟨op V⟩).toFunctor.mapIso ((StackInGroupoids.yonedaEquiv V X).counitIso.app x) ≪≫
      (Θ.app ⟨op V⟩).toFunctor.objObjPreimageIso y
  exact ⟨L', ⟨(StackInGroupoids.yonedaEquiv V Y).fullyFaithfulFunctor.preimageIso i⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic maps of scheme stacks come from the same map of schemes. -/
theorem preimage_homOfStrongTrans_eq_of_iso {V U : Scheme.{u}}
    {m m' : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    (i : m ≅ m') :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj U) m) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj U) m') := by
  have h := comp_preimage_homOfStrongTrans m (𝟙 V)
  have h' := comp_preimage_homOfStrongTrans m' (𝟙 V)
  rw [Category.id_comp] at h h'
  exact h.trans ((hom_eq (yoneda.obj U) ((i.hom.as.app ⟨op V⟩).toNatTrans.app
    (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩))).trans h'.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The map of schemes underlying a composite with the stack map of `e` is the composite with `e`. -/
theorem preimage_homOfStrongTrans_comp_schemeStackMap {V U' U : Scheme.{u}}
    (m : StackInGroupoids.Hom (schemeStack V) (schemeStack U')) (e : U' ⟶ U) :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj U)
        (m.vcomp (schemeStackMap e))) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj U') m) ≫ e := by
  have h := comp_preimage_homOfStrongTrans (m.vcomp (schemeStackMap e)) (𝟙 V)
  have h' := comp_preimage_homOfStrongTrans m (𝟙 V)
  rw [Category.id_comp] at h h'
  rw [h, h', HodgeAtoms.schemeStackMap_def]
  exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _

set_option backward.isDefEq.respectTransparency false in
/-- The stack map of `e` sends the identity point to the point `e`. -/
theorem schemeStackMap_app_id {U' U : Scheme.{u}} (e : U' ⟶ U) :
    ((schemeStackMap e).app ⟨op U'⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩) =
      (show ULift.{u + 1} (Discrete (U' ⟶ U)) from ⟨⟨e⟩⟩) := by
  rw [HodgeAtoms.schemeStackMap_def]
  exact congrArg (fun k : U' ⟶ U => (show ULift.{u + 1} (Discrete (U' ⟶ U)) from ⟨⟨k⟩⟩))
    (Category.id_comp e)

/-- In a bicategory, if `t ≫ s ≅ s' ≫ e`, `Θ ≫ σ ≅ s'` and `L' ≫ Θ ≅ L`, then
`(L' ≫ t) ≫ s ≅ (L ≫ σ) ≫ e`. -/
theorem nonempty_iso_of_lifted_square {B : Type*} [Bicategory B] {V P' P U U' R : B}
    (L' : V ⟶ P') (t : P' ⟶ P) (s : P ⟶ U) (s' : P' ⟶ U') (e : U' ⟶ U) (Θ : P' ⟶ R) (σ : R ⟶ U')
    (L : V ⟶ R) (c₁ : t ≫ s ≅ s' ≫ e) (c₂ : Θ ≫ σ ≅ s') (iL : L' ≫ Θ ≅ L) :
    Nonempty ((L' ≫ t) ≫ s ≅ (L ≫ σ) ≫ e) :=
  ⟨Bicategory.associator L' t s ≪≫ Bicategory.whiskerLeftIso L' c₁ ≪≫
    Bicategory.whiskerLeftIso L' (Bicategory.whiskerRightIso c₂.symm e) ≪≫
    (Bicategory.associator L' (Θ ≫ σ) e).symm ≪≫
    Bicategory.whiskerRightIso ((Bicategory.associator L' Θ σ).symm ≪≫
      Bicategory.whiskerRightIso iL σ) e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `W = V ×_Q Z` and `f : W ⟶ Z` the projection, `a : h_U ⟶ Z` a point and `e : U' ⟶ U` an
étale cover. If a map to the pullback of `a` to `U'` is universal among maps from images of
objects of `V`, then the base of its source is an étale chart of `W ×_Z U`. -/
theorem exists_etale_chart_of_universal_point {V Q W Z : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom W V} {f : StackInGroupoids.Hom W Z}
    {q : StackInGroupoids.Hom V Q} {i : StackInGroupoids.Hom Z Q}
    (hcart : IsTwoCartesian j f q i) {U U' : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) Z) (e : U' ⟶ U) [Etale e] (he : Surjective e)
    (y₀ : Pseudofunctor.CoGrothendieck V.toSchPseudofunctor)
    (Φ₀ : (Pseudofunctor.CoGrothendieck.map q).obj y₀ ⟶
      (Pseudofunctor.CoGrothendieck.map ((schemeStackMap e).vcomp (a.vcomp i))).obj
        ⟨U', show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩⟩)
    (h : ∀ (y : Pseudofunctor.CoGrothendieck V.toSchPseudofunctor)
      (p : (Pseudofunctor.CoGrothendieck.map q).obj y ⟶
        (Pseudofunctor.CoGrothendieck.map ((schemeStackMap e).vcomp (a.vcomp i))).obj
          ⟨U', show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩⟩),
      ∃! n : y ⟶ y₀, (Pseudofunctor.CoGrothendieck.map q).map n ≫ Φ₀ = p) :
    ∃ p : StackInGroupoids.Hom (schemeStack y₀.base) (twoFibreProductStack f a),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj y₀.base) (Y := yoneda.obj U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a))) = Φ₀.base ≫ e := by
  let P := twoFibreProductStack f a
  let s : StackInGroupoids.Hom P (schemeStack U) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a
  let t : StackInGroupoids.Hom P W := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a
  let P' := twoFibreProductStack s (schemeStackMap e)
  let s' : StackInGroupoids.Hom P' (schemeStack U') :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} s (schemeStackMap e)
  let t' : StackInGroupoids.Hom P' P :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} s (schemeStackMap e)
  have h2 : IsTwoCartesian (t.vcomp j) s q (a.vcomp i) :=
    isTwoCartesian_paste_left hcart (stackTwoFibreProductCartesianCell_isTwoCartesian f a) rfl rfl
  have h4 : IsTwoCartesian (t'.vcomp (t.vcomp j)) s' q ((schemeStackMap e).vcomp (a.vcomp i)) :=
    isTwoCartesian_paste_left h2
      (stackTwoFibreProductCartesianCell_isTwoCartesian s (schemeStackMap e)) rfl rfl
  obtain ⟨cell, hlift⟩ := h4.exists_lift_isEquivalence
  let Θ : StackInGroupoids.Hom P' (twoFibreProductStack q ((schemeStackMap e).vcomp (a.vcomp i))) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q ((schemeStackMap e).vcomp (a.vcomp i))
      (t'.vcomp (t.vcomp j)) s' cell
  have hΘ : Θ.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Θ).mpr fun T => hlift (op T)
  obtain ⟨L, hL, hLb⟩ := exists_fiberwiseEquiv_of_universal_point q U'
    ((schemeStackMap e).vcomp (a.vcomp i)) y₀ Φ₀ h
  obtain ⟨L', ⟨iL⟩⟩ := exists_lift_of_isFiberwiseEquiv Θ hΘ y₀.base L
  have hL' : L'.IsFiberwiseEquiv := by
    refine StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right (g := Θ) hΘ ?_
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    have hT := (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).mp hL T
    exact Functor.isEquivalence_of_iso (Cat.Hom.toNatIso
      ((Pseudofunctor.StrongTrans.isoApp iL ⟨op T⟩).symm))
  refine ⟨L'.vcomp t', IsRepresentableWith.precomp_fiberwiseEquiv L' hL' t'
      (twoFibreProductFst_isRepresentableWith s (schemeStackMap e)
        (schemeMap_isRepresentableWith e (P := @Etale) inferInstance)),
    IsRepresentableWith.precomp_fiberwiseEquiv L' hL' t'
      (twoFibreProductFst_isRepresentableWith s (schemeStackMap e)
        (schemeMap_isRepresentableWith e (P := @Surjective) he)), ?_⟩
  rw [← hLb, ← preimage_homOfStrongTrans_comp_schemeStackMap]
  obtain ⟨w⟩ := nonempty_iso_of_lifted_square (B := SchPseudofunctor.{u}) L' t' s s'
    (schemeStackMap e) Θ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q
      ((schemeStackMap e).vcomp (a.vcomp i))) L
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} s (schemeStackMap e))
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} q
      ((schemeStackMap e).vcomp (a.vcomp i)) (t'.vcomp (t.vcomp j)) s' cell) iL
  exact preimage_homOfStrongTrans_eq_of_iso w

end HodgeAtoms.Stack
