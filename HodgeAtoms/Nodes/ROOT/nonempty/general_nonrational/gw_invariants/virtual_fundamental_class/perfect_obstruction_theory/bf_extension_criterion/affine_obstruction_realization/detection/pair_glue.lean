module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.overlap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.pushout_stack_gluing.coherent
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

set_option backward.isDefEq.respectTransparency false in
/-- Given two ways to factor a map from the closed object of a square-zero
pushout through the two arms, any pair of overlap isomorphisms on the closed
object comes from a single map on the pushout. -/
theorem affineObstruction_pair_glue
    {U V W P : Scheme.{u}} [IsAffine U] [IsAffine V] [IsAffine W] [IsAffine P]
    {i : U ⟶ V} {j : U ⟶ W} {l : U ⟶ P} {b : V ⟶ P} {c : W ⟶ P}
    (hi : IsSquareZeroThickening i) (h : IsPushout i j b c)
    (hw₁ : (schemeStackMap (𝟙 U) ≫ schemeStackMap l : Rep(U) ⟶ Rep(P)) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(P)))
    (hw₂ : (schemeStackMap (𝟙 U) ≫ schemeStackMap l : Rep(U) ⟶ Rep(P)) =
      (schemeStackMap j ≫ schemeStackMap c : Rep(U) ⟶ Rep(P)))
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    {q : Rep(U) ⟶ S.toSchPseudofunctor}
    {v : Rep(V) ⟶ S.toSchPseudofunctor}
    {w : Rep(W) ⟶ S.toSchPseudofunctor}
    (γ₁ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor)
      ((schemeStackMap (𝟙 U)).vcomp q) ((schemeStackMap i).vcomp v))
    (γ₂ : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor)
      ((schemeStackMap (𝟙 U)).vcomp q) ((schemeStackMap j).vcomp w)) :
    ∃ (p : Rep(P) ⟶ S.toSchPseudofunctor),
      ∃ (t : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
            (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor)
            ((schemeStackMap l).vcomp p) q)
          (d : @Iso (Rep(V) ⟶ S.toSchPseudofunctor)
            (Bicategory.homCategory (Rep(V)) S.toSchPseudofunctor)
            ((schemeStackMap b).vcomp p) v)
          (e : @Iso (Rep(W) ⟶ S.toSchPseudofunctor)
            (Bicategory.homCategory (Rep(W)) S.toSchPseudofunctor)
            ((schemeStackMap c).vcomp p) w),
        pushoutOverlap hw₁ t d = γ₁ ∧ pushoutOverlap hw₂ t e = γ₂ := by
  have idU : (schemeStackMap (𝟙 U) : Rep(U) ⟶ Rep(U)) = 𝟙 (Rep(U)) :=
    (schemeStackMap_id_eq (X := U)).trans rfl
  have pushoutOverlap_hom : ∀ {X Z Y P T : SchPseudofunctor.{u}}
      {f : X ⟶ Z} {i : X ⟶ Y} {b : Z ⟶ P} {a : Y ⟶ P}
      (h : f ≫ b = i ≫ a) {q : P ⟶ T} {z : Z ⟶ T} {y : Y ⟶ T}
      (e : b ≫ q ≅ z) (d : a ≫ q ≅ y),
      (pushoutOverlap h e d).hom =
        (whiskerLeftIso f e).inv ≫ (associator f b q).inv ≫
          (whiskerRightIso (eqToIso h) q).hom ≫ (associator i a q).hom ≫
          (whiskerLeftIso i d).hom := by
    intro X Z Y P T f i b a h q z y e d
    have H := (pushoutOverlap_iff h e d (pushoutOverlap h e d)).mp rfl
    calc
      (pushoutOverlap h e d).hom
          = (pushoutOverlap h e d).hom ≫ 𝟙 (i ≫ y) := by rw [Category.comp_id]
      _ = (pushoutOverlap h e d).hom ≫
            ((whiskerLeftIso i d).inv ≫ (whiskerLeftIso i d).hom) := by rw [Iso.inv_hom_id]
      _ = ((pushoutOverlap h e d).hom ≫ (whiskerLeftIso i d).inv) ≫
            (whiskerLeftIso i d).hom := by rw [Category.assoc]
      _ = ((whiskerLeftIso f e).inv ≫ (associator f b q).inv ≫
            (whiskerRightIso (eqToIso h) q).hom ≫ (associator i a q).hom) ≫
            (whiskerLeftIso i d).hom := by rw [← H]
      _ = (whiskerLeftIso f e).inv ≫ (associator f b q).inv ≫
            (whiskerRightIso (eqToIso h) q).hom ≫ (associator i a q).hom ≫
            (whiskerLeftIso i d).hom := by simp only [Category.assoc]
  have pushoutOverlap_inv : ∀ {X Z Y P T : SchPseudofunctor.{u}}
      {f : X ⟶ Z} {i : X ⟶ Y} {b : Z ⟶ P} {a : Y ⟶ P}
      (h : f ≫ b = i ≫ a) {q : P ⟶ T} {z : Z ⟶ T} {y : Y ⟶ T}
      (e : b ≫ q ≅ z) (d : a ≫ q ≅ y),
      (pushoutOverlap h e d).inv =
        (whiskerLeftIso i d).inv ≫ (associator i a q).inv ≫
          (whiskerRightIso (eqToIso h) q).inv ≫ (associator f b q).hom ≫
          (whiskerLeftIso f e).hom := by
    intro X Z Y P T f i b a h q z y e d
    rw [← IsIso.inv_eq_of_hom_inv_id
      (show (pushoutOverlap h e d).hom ≫ (pushoutOverlap h e d).inv = 𝟙 (f ≫ z) from
        (pushoutOverlap h e d).hom_inv_id)]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [pushoutOverlap_hom h e d]
    simp only [Category.assoc]
    simp [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  have surj : ∀ {X Y P T : SchPseudofunctor.{u}}
      {f : X ⟶ X} (hf : f = 𝟙 X)
      {i : X ⟶ Y} {b : X ⟶ P} {a : Y ⟶ P}
      (h : f ≫ b = i ≫ a) {q : P ⟶ T} {z : X ⟶ T} {y : Y ⟶ T}
      (d : a ≫ q ≅ y) (γ : f ≫ z ≅ i ≫ y),
      ∃ e : b ≫ q ≅ z, pushoutOverlap h e d = γ := by
    intro X Y P T f hf i b a h q z y d γ
    subst hf
    let Tail : 𝟙 X ≫ (b ≫ q) ≅ i ≫ (a ≫ q) :=
      (α_ (𝟙 X) b q).symm ≪≫ whiskerRightIso (eqToIso h) q ≪≫ α_ i a q
    let E : 𝟙 X ≫ (b ≫ q) ≅ 𝟙 X ≫ z :=
      Tail ≪≫ whiskerLeftIso i d ≪≫ γ.symm
    let e : b ≫ q ≅ z := (λ_ (b ≫ q)).symm ≪≫ E ≪≫ (λ_ z)
    have he : whiskerLeftIso (𝟙 X) e = E := by
      apply Iso.ext
      simp only [whiskerLeftIso_hom, e, Iso.trans_hom, Iso.symm_hom]
      rw [whiskerLeft_comp, whiskerLeft_comp]
      rw [id_whiskerLeft, id_whiskerLeft, id_whiskerLeft]
      simp
    refine ⟨e, ?_⟩
    rw [pushoutOverlap_iff, he]
    simp only [E, Tail, Iso.trans_inv, Iso.symm_inv]
    simp
  have pair_id : ∀ {X Z Y P T : SchPseudofunctor.{u}}
      {f : X ⟶ Z} {i : X ⟶ Y} {b : Z ⟶ P} {a : Y ⟶ P}
      {g : X ⟶ X} {j : X ⟶ P}
      (h : f ≫ b = i ≫ a) (h₁ : g ≫ j = i ≫ a) (h₂ : g ≫ j = f ≫ b)
      {q : P ⟶ T} {z : Z ⟶ T} {y : Y ⟶ T} {r : X ⟶ T}
      (e : b ≫ q ≅ z) (d : a ≫ q ≅ y) (t : j ≫ q ≅ r),
      (pushoutOverlap h₂ t e).symm ≪≫ pushoutOverlap h₁ t d = pushoutOverlap h e d := by
    intro X Z Y P T f i b a g j h h₁ h₂ q z y r e d t
    apply Iso.ext
    rw [Iso.trans_hom, Iso.symm_hom]
    rw [pushoutOverlap_inv (h := h₂) (e := t) (d := e),
      pushoutOverlap_hom (h := h₁) (e := t) (d := d),
      pushoutOverlap_hom (h := h) (e := e) (d := d)]
    rw [show eqToIso h = eqToIso (h₂.symm.trans h₁) from
      congrArg eqToIso (Subsingleton.elim _ _)]
    rw [← eqToIso_trans h₂.symm h₁]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerRightIso_inv,
      eqToIso.hom, eqToIso.inv, comp_whiskerRight]
    simp [Iso.hom_inv_id_assoc]
  have h' : (schemeStackMap j ≫ schemeStackMap c : Rep(U) ⟶ Rep(P)) =
      (schemeStackMap i ≫ schemeStackMap b : Rep(U) ⟶ Rep(P)) :=
    hw₂.symm.trans hw₁
  obtain ⟨p, e, d, hcd, -⟩ :=
    exists_stack_thickening_pushout_coherent_gluing (X := U) (X' := V) (Z := W) (P := P)
      i j hi b c h h' S hS w v (γ₂.symm ≪≫ γ₁)
  obtain ⟨t, htd⟩ := surj idU hw₁ d γ₁
  have hpair := pair_id (h := h') (h₁ := hw₁) (h₂ := hw₂) e d t
  rw [hcd, htd] at hpair
  have hsecond : pushoutOverlap hw₂ t e = γ₂ := by
    have h2 : (pushoutOverlap hw₂ t e).symm = γ₂.symm := by
      have hcong := congrArg
        (fun u : @Iso (Rep(U) ⟶ S.toSchPseudofunctor)
            (Bicategory.homCategory (Rep(U)) S.toSchPseudofunctor)
            ((schemeStackMap j).vcomp w) ((schemeStackMap i).vcomp v) =>
          u ≪≫ γ₁.symm) hpair
      simpa [Iso.trans_assoc] using hcong
    simpa using congrArg Iso.symm h2
  exact ⟨p, t, d, e, htd, hsecond⟩

end HodgeAtoms.Stack
