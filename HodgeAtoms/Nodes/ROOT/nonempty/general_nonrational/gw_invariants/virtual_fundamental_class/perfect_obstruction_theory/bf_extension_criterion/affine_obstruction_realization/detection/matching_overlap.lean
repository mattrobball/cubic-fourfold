module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.overlap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

set_option backward.isDefEq.respectTransparency false in
/-- The overlap comparison for a commuting square of scheme maps agrees with the
comparison for the identity square on the source. -/
theorem affineObstruction_matching_overlap
    {U V W : Scheme.{u}} {i : U ⟶ V} {j : U ⟶ W} {b : V ⟶ W}
    (w : 𝟙 U ≫ j = i ≫ b)
    {S : StackInGroupoids.{u}}
    {q : Rep(U) ⟶ S.toSchPseudofunctor} {v : Rep(W) ⟶ S.toSchPseudofunctor}
    {t : Rep(V) ⟶ S.toSchPseudofunctor}
    (d : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor) ((schemeStackMap b).vcomp v) t) :
    ∃ (d₀ : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor) ((schemeStackMap (𝟙 V)).vcomp t) t)
    (hw : (schemeStackMap (𝟙 U) ≫ schemeStackMap j : Rep(U) ⟶ Rep(W)) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(W)))
    (hw₀ : (schemeStackMap (𝟙 U) ≫ schemeStackMap i : Rep(U) ⟶ Rep(V)) =
      (schemeStackMap i ≫ schemeStackMap (𝟙 V) : Rep(U) ⟶ Rep(V))),
      (∀ (e : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp v) q),
      ∃ (e₀ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap i).vcomp t) q),
      @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(W))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap b) hw v q t e d = @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
      (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀) ∧
      (∀ (e₀ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap i).vcomp t) q),
      ∃ (e : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp v) q),
      @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(W))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap b) hw v q t e d = @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
      (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀) := by
  have hIdU : schemeStackMap (𝟙 U) = (𝟙 (Rep(U)) : Rep(U) ⟶ Rep(U)) :=
    HodgeAtoms.schemeStackMap_id_eq U
  have hIdV : schemeStackMap (𝟙 V) = (𝟙 (Rep(V)) : Rep(V) ⟶ Rep(V)) :=
    HodgeAtoms.schemeStackMap_id_eq V
  have hw : (schemeStackMap (𝟙 U) ≫ schemeStackMap j : Rep(U) ⟶ Rep(W)) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(W)) := by
    calc (schemeStackMap (𝟙 U) ≫ schemeStackMap j : Rep(U) ⟶ Rep(W))
        = schemeStackMap (𝟙 U ≫ j) :=
          (HodgeAtoms.Stack.schemeStackMap_comp_eq (𝟙 U) j).symm
      _ = schemeStackMap (i ≫ b) := by rw [w]
      _ = (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(W)) :=
          HodgeAtoms.Stack.schemeStackMap_comp_eq i b
  have hw₀ : (schemeStackMap (𝟙 U) ≫ schemeStackMap i : Rep(U) ⟶ Rep(V)) =
      (schemeStackMap i ≫ schemeStackMap (𝟙 V) : Rep(U) ⟶ Rep(V)) := by
    calc (schemeStackMap (𝟙 U) ≫ schemeStackMap i : Rep(U) ⟶ Rep(V))
        = schemeStackMap (𝟙 U ≫ i) :=
          (HodgeAtoms.Stack.schemeStackMap_comp_eq (𝟙 U) i).symm
      _ = schemeStackMap (i ≫ 𝟙 V) := by rw [(IsPushout.id_vert i).w.symm]
      _ = (schemeStackMap i ≫ schemeStackMap (𝟙 V) : Rep(U) ⟶ Rep(V)) :=
          HodgeAtoms.Stack.schemeStackMap_comp_eq i (𝟙 V)
  let d₀ : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor)
      ((schemeStackMap (𝟙 V)).vcomp t) t := by
    rw [hIdV]
    exact Bicategory.leftUnitor (B := SchPseudofunctor.{u}) t
  have hsurj_eq_id : ∀ {X Y P S' : SchPseudofunctor.{u}}
      {f : X ⟶ X} {i' : X ⟶ Y} {b' : X ⟶ P} {a' : Y ⟶ P}
      (hf : f = 𝟙 X) (h : f ≫ b' = i' ≫ a') {q' : P ⟶ S'} {z' : X ⟶ S'} {y' : Y ⟶ S'}
      (d' : a' ≫ q' ≅ y'),
      Function.Surjective (fun e' : b' ≫ q' ≅ z' =>
        @pushoutOverlap SchPseudofunctor.{u} _ X X Y P S' f i' b' a' h q' z' y' e' d') := by
    intro X Y P S' f i' b' a' hf h q' z' y' d'
    subst f
    intro γ
    let T : 𝟙 X ≫ (b' ≫ q') ≅ i' ≫ y' :=
      (associator (𝟙 X) b' q').symm ≪≫ whiskerRightIso (eqToIso h) q' ≪≫
        associator i' a' q' ≪≫ whiskerLeftIso i' d'
    let t' : 𝟙 X ≫ z' ≅ 𝟙 X ≫ (b' ≫ q') := γ ≪≫ T.symm
    let e' : b' ≫ q' ≅ z' := (λ_ (b' ≫ q')).symm ≪≫ t'.symm ≪≫ λ_ z'
    refine ⟨e', ?_⟩
    have he : whiskerLeftIso (𝟙 X) e' = t'.symm := by
      apply Iso.ext
      change 𝟙 X ◁ e'.hom = t'.symm.hom
      dsimp only [e']
      simp only [Iso.trans_hom, Iso.symm_hom, id_whiskerLeft, Iso.hom_inv_id,
        Iso.hom_inv_id_assoc, Category.comp_id, Category.assoc]
    have hpush : @pushoutOverlap SchPseudofunctor.{u} _ X X Y P S' (𝟙 X) i' b' a' h q' z' y' e' d' = γ := by
      refine (pushoutOverlap_iff h e' d' γ).mpr ?_
      rw [he]
      dsimp only [t', T]
      simp only [Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
        Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Category.comp_id, Category.assoc]
    exact hpush
  have surj1 : Function.Surjective (fun e : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap j).vcomp v) q =>
      @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(W))
        S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap j)
        (schemeStackMap b) hw v q t e d) :=
    hsurj_eq_id (X := Rep(U)) (Y := Rep(V)) (P := Rep(W)) (S' := S.toSchPseudofunctor)
      (f := schemeStackMap (𝟙 U)) (i' := schemeStackMap i)
      (b' := schemeStackMap j) (a' := schemeStackMap b)
      (hf := hIdU) (h := hw) (q' := v) (z' := q) (y' := t) (d' := d)
  have surj2 : Function.Surjective (fun e₀ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor) ((schemeStackMap i).vcomp t) q =>
      @pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
        S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
        (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀) :=
    hsurj_eq_id (X := Rep(U)) (Y := Rep(V)) (P := Rep(V)) (S' := S.toSchPseudofunctor)
      (f := schemeStackMap (𝟙 U)) (i' := schemeStackMap i)
      (b' := schemeStackMap i) (a' := schemeStackMap (𝟙 V))
      (hf := hIdU) (h := hw₀) (q' := t) (z' := q) (y' := t) (d' := d₀)
  refine ⟨d₀, hw, hw₀, ?_, ?_⟩
  · intro e
    obtain ⟨e₀, heq⟩ := surj2 (@pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(W))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap j)
      (schemeStackMap b) hw v q t e d)
    exact ⟨e₀, heq.symm⟩
  · intro e₀
    obtain ⟨e, heq⟩ := surj1 (@pushoutOverlap SchPseudofunctor.{u} _ (Rep(U)) (Rep(U)) (Rep(V)) (Rep(V))
      S.toSchPseudofunctor (schemeStackMap (𝟙 U)) (schemeStackMap i) (schemeStackMap i)
      (schemeStackMap (𝟙 V)) hw₀ t q t e₀ d₀)
    exact ⟨e, heq⟩

end HodgeAtoms.Stack
