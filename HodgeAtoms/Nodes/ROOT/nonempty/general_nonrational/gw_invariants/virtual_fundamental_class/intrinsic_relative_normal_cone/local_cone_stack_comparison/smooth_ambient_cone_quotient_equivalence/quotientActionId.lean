module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.catIsoMkComp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionNatural

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory


namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

local notation "coordOf" w:arg =>
  normalActionScalarCoordinate (N := S.Z.X) (X := schemeStack X) S.Z.toBase
    (schemeStackMap (𝟙 X)) ⟨_, w⟩

private lemma actionNat_id_app_RHS {T : Scheme.{0}} (g : T ⟶ X)
    (xQ : S.Q.obj ⟨op (Over.mk g)⟩) (r : Γ(T, ⊤))
    (hdom1 : (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj xQ))
    (p2 : S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r) ((S.fibFunctor (Over.mk g)).obj xQ) =
      S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)) :
    eqToHom (congrArg (S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)) hdom1) ≫
      S.scaleFiberMap (Scheme.Hom.appTop (𝟙 T) r)
        ((S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app ((S.fibFunctor (Over.mk g)).obj xQ)) ≫
      eqToHom p2 =
    eqToHom (S.scaleFiberObj_mk g (Scheme.Hom.appTop (𝟙 T) r) ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) ≫
      eqToHom (congrArg (fun c => (S.fibFunctor (Over.mk g)).obj
        ((S.scaleQ (Over.mk g) c).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)))
        (by rw [Scheme.Hom.id_appTop]; rfl : Scheme.Hom.appTop (𝟙 T) r = r)) ≫
      (S.fibFunctor (Over.mk g)).map
        ((S.scaleQ (Over.mk g) r).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ)) ≫
      eqToHom (S.scaleFiberObj_mk g r xQ).symm := by
  have hrEq : Scheme.Hom.appTop (𝟙 T) r = r := by rw [Scheme.Hom.id_appTop]; rfl
  have hmapId1 := S.mapId_fibFunctor g xQ hdom1
  have hscale_eqToHom : ∀ {b₁ b₂ : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (hb : b₁ = b₂) (s : Γ(T, ⊤)),
      S.scaleFiberMap s (eqToHom hb) = eqToHom (congrArg (S.scaleFiberObj s) hb) := by
    rintro b₁ _ rfl s; exact S.scaleFiberMap_id s b₁
  rw [← Category.assoc, ← hscale_eqToHom hdom1, ← S.scaleFiberMap_comp, hmapId1]
  have hscMk := S.scaleFiberMap_mk g (Scheme.Hom.appTop (𝟙 T) r)
    ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ)
  rw [hscMk, Category.assoc, Category.assoc, eqToHom_trans]
  have htr : ∀ {c₁ c₂ : Γ(T, ⊤)} (hc : c₁ = c₂)
      (q : (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) c₁).obj xQ) =
        S.scaleFiberObj c₂ ((S.fibFunctor (Over.mk g)).obj xQ)),
      (S.fibFunctor (Over.mk g)).map
          ((S.scaleQ (Over.mk g) c₁).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ)) ≫
        eqToHom q =
      eqToHom (congrArg (fun c => (S.fibFunctor (Over.mk g)).obj
          ((S.scaleQ (Over.mk g) c).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ))) hc) ≫
      (S.fibFunctor (Over.mk g)).map
          ((S.scaleQ (Over.mk g) c₂).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ)) ≫
      eqToHom (S.scaleFiberObj_mk g c₂ xQ).symm := by
    rintro c₁ _ rfl q
    simp only [eqToHom_refl, Category.id_comp]
  rw [htr hrEq]

private lemma mapId_transport_gen {C : Cat.{0, 1}} {F G : C ⥤ C}
    (hG : G = 𝟭 C) (η : F ⟶ G) {a b c : C} (ha : a = b) (hdom : c = F.obj b) (u : c ⟶ G.obj b)
    (h : eqToHom hdom ≫ η.app b = u) :
    η.app a = eqToHom (congrArg F.obj ha) ≫ eqToHom hdom.symm ≫ u ≫ eqToHom (congrArg G.obj ha.symm) := by
  subst ha; subst hG
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [← h, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private lemma actionNat_id_app_comm {T : Scheme.{0}} (g : T ⟶ X)
    (xQ : S.Q.obj ⟨op (Over.mk g)⟩) (r : Γ(T, ⊤))
    (q1 : (S.fibFunctor (Over.mk g)).obj
        ((S.scaleQ (Over.mk g) ((Over.Hom.left (𝟙 (Over.mk g))).appTop r)).obj
          ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj xQ)) =
      (S.fibFunctor (Over.mk (𝟙 T ≫ g))).obj
        ((S.scaleQ (Over.mk (𝟙 T ≫ g)) (Scheme.Hom.appTop (𝟙 T) r)).obj
          ((S.Q.map (Over.homMk (𝟙 T) rfl : Over.mk (𝟙 T ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj xQ)))
    (q2 : (S.fibFunctor (Over.mk (𝟙 T ≫ g))).obj
        ((S.Q.map (Over.homMk (𝟙 T) rfl : Over.mk (𝟙 T ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g) r).obj xQ)) =
      (S.fibFunctor (Over.mk g)).obj
        ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ))) :
    eqToHom q1 ≫
      (S.fibFunctor (Over.mk (𝟙 T ≫ g))).map
        ((S.scaleQRestrictIso (Over.homMk (𝟙 T) rfl : Over.mk (𝟙 T ≫ g) ⟶ Over.mk g) r).hom.app xQ) ≫
      eqToHom q2 =
    (S.fibFunctor (Over.mk g)).map ((S.scaleQRestrictIso (𝟙 (Over.mk g)) r).hom.app xQ) := by
  have hgEq : 𝟙 T ≫ g = g := Category.id_comp g
  have hsub : ∀ (g₁ : T ⟶ X) (hg₁ : g₁ = g) (f' : Over.mk g₁ ⟶ Over.mk g) (hf' : f'.left = 𝟙 T)
      (h1 : (S.fibFunctor (Over.mk g)).obj
          ((S.scaleQ (Over.mk g) ((Over.Hom.left (𝟙 (Over.mk g))).appTop r)).obj
            ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj xQ)) =
        (S.fibFunctor (Over.mk g₁)).obj
          ((S.scaleQ (Over.mk g₁) (f'.left.appTop r)).obj
            ((S.Q.map f'.op.toLoc).toFunctor.obj xQ)))
      (h2 : (S.fibFunctor (Over.mk g₁)).obj
          ((S.Q.map f'.op.toLoc).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ)) =
        (S.fibFunctor (Over.mk g)).obj
          ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ))),
      eqToHom h1 ≫
        (S.fibFunctor (Over.mk g₁)).map ((S.scaleQRestrictIso f' r).hom.app xQ) ≫
        eqToHom h2 =
      (S.fibFunctor (Over.mk g)).map ((S.scaleQRestrictIso (𝟙 (Over.mk g)) r).hom.app xQ) := by
    intro g₁ hg₁ f' hf' h1 h2
    subst hg₁
    have hfEq : f' = 𝟙 (Over.mk g₁) := by ext1; exact hf'
    subst hfEq
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact hsub (𝟙 T ≫ g) hgEq (Over.homMk (𝟙 T) rfl) rfl q1 q2

set_option backward.isDefEq.respectTransparency false in
private lemma scaleQRestrictIso_id_fib {T : Scheme.{0}} (g : T ⟶ X)
    (r : Γ(T, ⊤)) (xQ : S.Q.obj ⟨op (Over.mk g)⟩)
    (hq1 : (S.fibFunctor (Over.mk g)).obj
          ((S.scaleQ (Over.mk g) r).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) =
        (S.fibFunctor (Over.mk g)).obj
          ((S.scaleQ (Over.mk g) ((Over.Hom.left (𝟙 (Over.mk g))).appTop r)).obj
            ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj xQ)))
    (hq2 : (S.fibFunctor (Over.mk g)).obj
          ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ)) =
        (S.fibFunctor (Over.mk g)).obj
          ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ))) :
    eqToHom hq1 ≫
      (S.fibFunctor (Over.mk g)).map ((S.scaleQRestrictIso (𝟙 (Over.mk g)) r).hom.app xQ) ≫
      eqToHom hq2 ≫
      (S.fibFunctor (Over.mk g)).map
        ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app ((S.scaleQ (Over.mk g) r).obj xQ)) =
    (S.fibFunctor (Over.mk g)).map
      ((S.scaleQ (Over.mk g) r).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ)) := by
  conv_lhs => rhs; rhs; rw [eqToHom_refl, Category.id_comp]
  have h := congrArg (S.fibFunctor (Over.mk g)).map (S.scaleQRestrictIso_id (Over.mk g) r xQ)
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map] at h
  exact h

lemma rebaseRestriction {C : Type*} [Category* C]
    {A B D : C}
    (p : A = B) (q : B = D) ⦃E F : C⦄ (f : D ⟶ E) (u : E = F) ⦃G H : C⦄ (v : F = G) (w : G = H)
    ⦃I J : C⦄ (a : A = I) (b : I = J) ⦃K : C⦄ (g : J ⟶ K) (c : K = H)
    (h : ∀ (d : J = D) (e : E = K), eqToHom d ≫ f ≫ eqToHom e = g) :
    eqToHom p ≫ eqToHom q ≫ f ≫ eqToHom u ≫ eqToHom v ≫ eqToHom w =
      eqToHom a ≫ eqToHom b ≫ g ≫ eqToHom c := by
  specialize h (b.symm.trans (a.symm.trans (p.trans q))) ((u.trans (v.trans w)).trans c.symm)
  subst B
  subst D
  subst F
  subst G
  subst H
  subst I
  subst J
  subst K
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

private lemma rebaseIdentityRestriction {C : Type*} [Category* C]
    {A B D : C}
    (p : A = B) (q : B = D) ⦃E F : C⦄ (f : D ⟶ E) (u : E = F) ⦃G H : C⦄ (v : F = G) (w : G = H)
    ⦃I J : C⦄ (a : A = I) (b : I = J) ⦃K : C⦄ (g : J ⟶ K) (c : K = H)
    (h : ∀ (d : J = D) (e : E = K), eqToHom d ≫ f ≫ eqToHom e = g)
    ⦃M N : C⦄ (z : F ⟶ N) (m : H ⟶ M) (t : M = N)
    (hz : z = eqToHom v ≫ eqToHom w ≫ m ≫ eqToHom t)
    ⦃L : C⦄ (l : I = L) (n : L ⟶ M)
    (hn : ∀ (d : L = J), eqToHom d ≫ g ≫ eqToHom c ≫ m = n) :
    eqToHom p ≫ (eqToHom q ≫ f ≫ eqToHom u) ≫ z =
      eqToHom a ≫ eqToHom l ≫ n ≫ eqToHom t := by
  specialize h (b.symm.trans (a.symm.trans (p.trans q))) ((u.trans (v.trans w)).trans c.symm)
  specialize hn (l.symm.trans b)
  subst B D F G H I J K L N
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h hz hn ⊢
  rw [hz, h, hn]

private lemma actionNat_id_app_LHS {T : Scheme.{0}} (g : T ⟶ X)
    (xQ : S.Q.obj ⟨op (Over.mk g)⟩) (r : Γ(T, ⊤))
    (p1 : S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r) ((S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj xQ)) =
      (S.fibFunctor (Over.mk ((𝟙 T) ≫ g))).obj
        ((S.scaleQ (Over.mk ((𝟙 T) ≫ g)) (Scheme.Hom.appTop (𝟙 T) r)).obj
          ((S.Q.map (Over.homMk (𝟙 T) rfl : Over.mk ((𝟙 T) ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj xQ)))
    (p1R : (S.fibFunctor (Over.mk ((𝟙 T) ≫ g))).obj
        ((S.Q.map (Over.homMk (𝟙 T) rfl : Over.mk ((𝟙 T) ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g) r).obj xQ)) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj (S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)))
    (hdom1 : (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj xQ)) :
    eqToHom (congrArg (S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)) hdom1) ≫
    (eqToHom p1 ≫
        (S.fibFunctor (Over.mk ((𝟙 T) ≫ g))).map
          ((S.scaleQRestrictIso (Over.homMk (𝟙 T) rfl : Over.mk ((𝟙 T) ≫ g) ⟶ Over.mk g) r).hom.app xQ) ≫
        eqToHom p1R) ≫
      (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)) =
    eqToHom (S.scaleFiberObj_mk g (Scheme.Hom.appTop (𝟙 T) r) ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) ≫
      eqToHom (congrArg (fun c => (S.fibFunctor (Over.mk g)).obj
        ((S.scaleQ (Over.mk g) c).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)))
        (by rw [Scheme.Hom.id_appTop]; rfl : Scheme.Hom.appTop (𝟙 T) r = r)) ≫
      (S.fibFunctor (Over.mk g)).map
        ((S.scaleQ (Over.mk g) r).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ)) ≫
      eqToHom (S.scaleFiberObj_mk g r xQ).symm := by
  let fId : Over.mk (𝟙 T ≫ g) ⟶ Over.mk g := Over.homMk (𝟙 T) rfl
  have hidQ : (𝟙 (Over.mk g)).op.toLoc = 𝟙 (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over X)ᵒᵖ) := rfl
  have hidT : (𝟙 T).op.toLoc = 𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ) := rfl
  have hgEq : 𝟙 T ≫ g = g := Category.id_comp g
  have hdom_gen : ∀ (y : S.Q.obj ⟨op (Over.mk g)⟩),
      (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj y) =
        (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj y) := by
    as_aux_lemma =>
     intro y
     rw [← hidT, ← hidQ, S.pull_obj_fibFunctor (𝟙 T) g y]
     have hsub : ∀ (g₁ : T ⟶ X) (hg₁ : g₁ = g) (f' : Over.mk g₁ ⟶ Over.mk g) (hf' : f'.left = 𝟙 T),
         (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj y) =
         (S.fibFunctor (Over.mk g₁)).obj ((S.Q.map f'.op.toLoc).toFunctor.obj y) := by
       intro g₁ hg₁ f' hf'; subst hg₁
       have hfEq : f' = 𝟙 (Over.mk g₁) := by ext1; exact hf'
       subst hfEq; rfl
     exact hsub (𝟙 T ≫ g) hgEq fId rfl
  have hdom2 : (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ)) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj xQ)) :=
    hdom_gen ((S.scaleQ (Over.mk g) r).obj xQ)
  have hdom1_scale : S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)
        ((S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) =
      S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)
        ((S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj xQ)) :=
    congrArg (S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)) hdom1
  have hmapId2' := mapId_transport_gen (G := 𝟭 _) rfl (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans
    (S.scaleFiberObj_mk g r xQ) hdom2
    ((S.fibFunctor (Over.mk g)).map
      ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app ((S.scaleQ (Over.mk g) r).obj xQ)))
    (S.mapId_fibFunctor g ((S.scaleQ (Over.mk g) r).obj xQ) hdom2)
  have hq1_id : (S.fibFunctor (Over.mk g)).obj
        ((S.scaleQ (Over.mk g) (Scheme.Hom.appTop (𝟙 T) r)).obj
          ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) =
      (S.fibFunctor (Over.mk g)).obj
        ((S.scaleQ (Over.mk g) ((Over.Hom.left (𝟙 (Over.mk g))).appTop r)).obj
          ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj xQ)) :=
    congrArg (fun k => (S.fibFunctor (Over.mk g)).obj
      ((S.scaleQ (Over.mk g) (Scheme.Hom.appTop (𝟙 T) r)).obj ((S.Q.map k).toFunctor.obj xQ))) hidQ.symm
  have hq2_id : (S.fibFunctor (Over.mk g)).obj
        ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ)) =
      (S.fibFunctor (Over.mk g)).obj
        ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ)) :=
    congrArg (fun k => (S.fibFunctor (Over.mk g)).obj ((S.Q.map k).toFunctor.obj ((S.scaleQ (Over.mk g) r).obj xQ))) hidQ
  have hstep := S.actionNat_id_app_comm g xQ r
  have hr1 := rebaseIdentityRestriction (C := S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) hdom1_scale p1
  have hr2 := hr1 ((S.fibFunctor (Over.mk (𝟙 T ≫ g))).map ((S.scaleQRestrictIso fId r).hom.app xQ)) p1R
  have hv := congrArg (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj
    (S.scaleFiberObj_mk g r xQ)
  have hw := hdom2.symm
  have hr3 := hr2 hv hw
  have hr4 := hr3 (S.scaleFiberObj_mk g (Scheme.Hom.appTop (𝟙 T) r) ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) hq1_id
  have hreb := hr4 ((S.fibFunctor (Over.mk g)).map ((S.scaleQRestrictIso (𝟙 (Over.mk g)) r).hom.app xQ)) hq2_id
  have hpre := hreb hstep
  have hidmid := hpre
    ((S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)))
    ((S.fibFunctor (Over.mk g)).map
      ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app ((S.scaleQ (Over.mk g) r).obj xQ)))
    (S.scaleFiberObj_mk g r xQ).symm
  dsimp only [fId, Over.mk_left, Over.mk_hom, Over.homMk_left, Functor.comp_obj,
    Cat.Hom.id_toFunctor, Functor.id_obj, LocallyDiscrete.id_as, Quiver.Hom.toLoc] at hidmid hmapId2'
  with_reducible_and_instances have hmid := hidmid hmapId2'
  have hrEq : Scheme.Hom.appTop (𝟙 T) r = r := by rw [Scheme.Hom.id_appTop]; rfl
  have hl := congrArg (fun c => (S.fibFunctor (Over.mk g)).obj
        ((S.scaleQ (Over.mk g) c).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ))) hrEq
  let hn : (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj
      ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) ⟶
      (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj xQ) :=
    (S.fibFunctor (Over.mk g)).map
        ((S.scaleQ (Over.mk g) r).map ((S.Q.mapId ⟨op (Over.mk g)⟩).hom.toNatTrans.app xQ))
  have hh := fun d => S.scaleQRestrictIso_id_fib g r xQ d hq2_id
  dsimp only [Over.mk_left, Over.mk_hom, Over.homMk_left, Functor.comp_obj,
    Cat.Hom.id_toFunctor, Functor.id_obj, LocallyDiscrete.id_as, Quiver.Hom.toLoc] at hl hh
  with_reducible_and_instances have hres := hmid hl hn hh
  dsimp only [fId, Over.mk_left, Over.mk_hom, Over.homMk_left, Functor.comp_obj,
    Cat.Hom.id_toFunctor, Functor.id_obj, LocallyDiscrete.id_as, Quiver.Hom.toLoc, hn] at hres ⊢
  with_reducible_and_instances exact hres

private lemma actionNat_id_app_mk {T : Scheme.{0}} (g : T ⟶ X)
    (xQ : S.Q.obj ⟨op (Over.mk g)⟩) (r : Γ(T, ⊤))
    (p1 : S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r) ((S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj xQ)) =
      (S.fibFunctor (Over.mk ((𝟙 T) ≫ g))).obj
        ((S.scaleQ (Over.mk ((𝟙 T) ≫ g)) (Scheme.Hom.appTop (𝟙 T) r)).obj
          ((S.Q.map (Over.homMk (𝟙 T) rfl : Over.mk ((𝟙 T) ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj xQ)))
    (p1R : (S.fibFunctor (Over.mk ((𝟙 T) ≫ g))).obj
        ((S.Q.map (Over.homMk (𝟙 T) rfl : Over.mk ((𝟙 T) ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g) r).obj xQ)) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj (S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)))
    (p2 : S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r) ((S.fibFunctor (Over.mk g)).obj xQ) = S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)) :
    (eqToHom p1 ≫
        (S.fibFunctor (Over.mk ((𝟙 T) ≫ g))).map
          ((S.scaleQRestrictIso (Over.homMk (𝟙 T) rfl : Over.mk ((𝟙 T) ≫ g) ⟶ Over.mk g) r).hom.app xQ) ≫
        eqToHom p1R) ≫
      (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.scaleFiberObj r ((S.fibFunctor (Over.mk g)).obj xQ)) =
    S.scaleFiberMap (Scheme.Hom.appTop (𝟙 T) r) ((S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app ((S.fibFunctor (Over.mk g)).obj xQ)) ≫ eqToHom p2 := by
  let fId : Over.mk (𝟙 T ≫ g) ⟶ Over.mk g := Over.homMk (𝟙 T) rfl
  have hidT : (𝟙 T).op.toLoc = 𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ) := rfl
  have hidQ : (𝟙 (Over.mk g)).op.toLoc = 𝟙 (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over X)ᵒᵖ) := rfl
  have hgEq : 𝟙 T ≫ g = g := Category.id_comp g
  have hdom_gen : ∀ (y : S.Q.obj ⟨op (Over.mk g)⟩),
      (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj y) =
        (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj y) := by
    as_aux_lemma =>
     intro y
     rw [← hidT, ← hidQ, S.pull_obj_fibFunctor (𝟙 T) g y]
     have hsub : ∀ (g₁ : T ⟶ X) (hg₁ : g₁ = g) (f' : Over.mk g₁ ⟶ Over.mk g) (hf' : f'.left = 𝟙 T),
         (S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 (Over.mk g)).op.toLoc).toFunctor.obj y) =
         (S.fibFunctor (Over.mk g₁)).obj ((S.Q.map f'.op.toLoc).toFunctor.obj y) := by
       intro g₁ hg₁ f' hf'; subst hg₁
       have hfEq : f' = 𝟙 (Over.mk g₁) := by ext1; exact hf'
       subst hfEq; rfl
     exact hsub (𝟙 T ≫ g) hgEq fId rfl
  have hdom1 := hdom_gen xQ
  have hdom1_scale : S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)
        ((S.fibFunctor (Over.mk g)).obj ((S.Q.map (𝟙 ⟨op (Over.mk g)⟩)).toFunctor.obj xQ)) =
      S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)
        ((S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj xQ)) :=
    congrArg (S.scaleFiberObj (Scheme.Hom.appTop (𝟙 T) r)) hdom1
  apply (Iso.cancel_iso_hom_left (eqToIso hdom1_scale) _ _).mp
  dsimp only [eqToIso.hom]
  have hRHS := S.actionNat_id_app_RHS g xQ r hdom1 p2
  have hLHS := S.actionNat_id_app_LHS g xQ r p1 p1R hdom1
  with_reducible_and_instances exact hLHS.trans hRHS.symm

lemma actionNat_id_app_aux {T : Scheme.{0}} (idT : T ⟶ T) (hidT_eq : idT = 𝟙 T)
    (g : T ⟶ X)
    (xQ : S.Q.obj ⟨op (Over.mk g)⟩)
    {a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩}
    (ha : (S.fibFunctor (Over.mk g)).obj xQ = a)
    {a' : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩}
    (ha' : a' = (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj a)
    (u_id : a' ⟶ a)
    (hu_id : HEq u_id ((S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app a))
    (r r' : Γ(T, ⊤)) (hr' : r' = idT.appTop r)
    (p1 : S.scaleFiberObj r' a' =
      (S.fibFunctor (Over.mk (idT ≫ g))).obj
        ((S.scaleQ (Over.mk (idT ≫ g)) (idT.appTop r)).obj
          ((S.Q.map (Over.homMk idT rfl : Over.mk (idT ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj xQ)))
    (p1R : (S.fibFunctor (Over.mk (idT ≫ g))).obj
        ((S.Q.map (Over.homMk idT rfl : Over.mk (idT ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g) r).obj xQ)) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj (S.scaleFiberObj r a))
    (p2 : S.scaleFiberObj r' a = S.scaleFiberObj r a) :
    (eqToHom p1 ≫
        (S.fibFunctor (Over.mk (idT ≫ g))).map
          ((S.scaleQRestrictIso (Over.homMk idT rfl : Over.mk (idT ≫ g) ⟶ Over.mk g) r).hom.app xQ) ≫
        eqToHom p1R) ≫
      (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.scaleFiberObj r a) =
    S.scaleFiberMap r' u_id ≫ eqToHom p2 := by
  subst hidT_eq
  subst ha'; cases eq_of_heq hu_id
  subst ha; subst r'
  exact S.actionNat_id_app_mk g xQ r p1 p1R p2



end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
