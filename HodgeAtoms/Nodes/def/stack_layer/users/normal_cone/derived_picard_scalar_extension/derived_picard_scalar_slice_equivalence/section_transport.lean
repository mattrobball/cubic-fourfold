module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic

/-!
# Pushforwards and functors carrying sections

A functor between categories of quotient objects over two sites which carries sections intertwines
the pushforwards along corresponding endomorphisms of the two arrows.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u₁ v₁ u₂ v₂ w

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  [HasWeakSheafify J₁ (Type w)] [J₁.WEqualsLocallyBijective (Type w)]
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  [HasWeakSheafify J₂ (Type w)] [J₂.WEqualsLocallyBijective (Type w)]
  {A B : Sheaf J₁ AddCommGrpCat.{w}} {A' B' : Sheaf J₂ AddCommGrpCat.{w}}

/-- The class of the image of a section under a morphism of quotient objects, in a pushforward. -/
theorem QuotientObject.pushforward_map_toMap {d : A ⟶ B} (φ₀ : A ⟶ A) (φ₁ : B ⟶ B)
    (comm : d ≫ φ₁ = φ₀ ≫ d) {x y : QuotientObject J₁ A B d} (f : x ⟶ y) (X : C₁)
    (p : x.torsor.sheaf.obj.obj (op X)) :
    ((QuotientObject.pushforward φ₀ φ₁ comm).map f).toIso.hom.hom.hom.app (op X)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf J₁).map φ₀)).hom.app (op X) p) =
      (y.torsor.toMap ((abelianSheafToGrpSheaf J₁).map φ₀)).hom.app (op X)
        (f.toIso.hom.hom.hom.app (op X) p) :=
  congrArg (fun k => k.hom.app (op X) p) (Sheaf.Torsor.toMap_mapLift _ _ :
    x.torsor.toMap ((abelianSheafToGrpSheaf J₁).map φ₀) ≫
      ((QuotientObject.pushforward φ₀ φ₁ comm).map f).toIso.hom.hom = _)

/-- A functor of quotient objects carrying sections, compatibly with restrictions, the group
actions, the maps to the target sheaves and morphisms, intertwines the pushforwards along
corresponding endomorphisms, compatibly with the classes of sections. -/
@[blueprint "pushforward_iso_of_section_transport"]
theorem QuotientObject.exists_pushforward_iso_of_transport (i : C₂ ⥤ C₁) {d : A ⟶ B}
    {d' : A' ⟶ B'} (α : ∀ W : C₂, A.obj.obj (op (i.obj W)) → A'.obj.obj (op W))
    (β : ∀ W : C₂, B.obj.obj (op (i.obj W)) → B'.obj.obj (op W))
    (hα : ∀ W, Function.Surjective (α W)) (a₀ : A ⟶ A) (a₁ : B ⟶ B) (c : d ≫ a₁ = a₀ ≫ d)
    (b₀ : A' ⟶ A') (b₁ : B' ⟶ B') (c' : d' ≫ b₁ = b₀ ≫ d')
    (h₀ : ∀ W a, b₀.hom.app (op W) (α W a) = α W (a₀.hom.app (op (i.obj W)) a))
    (h₁ : ∀ W b, b₁.hom.app (op W) (β W b) = β W (a₁.hom.app (op (i.obj W)) b))
    (F : QuotientObject J₁ A B d ⥤ QuotientObject J₂ A' B' d')
    (sec : ∀ (x : QuotientObject J₁ A B d) (W : C₂),
      x.torsor.sheaf.obj.obj (op (i.obj W)) → (F.obj x).torsor.sheaf.obj.obj (op W))
    (sec_bij : ∀ x W, Function.Bijective (sec x W))
    (sec_res : ∀ (x : QuotientObject J₁ A B d) {W W' : C₂} (g : W' ⟶ W)
      (p : x.torsor.sheaf.obj.obj (op (i.obj W))),
      (F.obj x).torsor.sheaf.obj.map g.op (sec x W p) =
        sec x W' (x.torsor.sheaf.obj.map (i.map g).op p))
    (sec_smul : ∀ (x : QuotientObject J₁ A B d) (W : C₂) (a : A.obj.obj (op (i.obj W)))
      (p : x.torsor.sheaf.obj.obj (op (i.obj W))),
      sec x W (abelianSheafToGrpSheafObjEquiv A (op (i.obj W)) (Multiplicative.ofAdd a) • p) =
        abelianSheafToGrpSheafObjEquiv A' (op W) (Multiplicative.ofAdd (α W a)) • sec x W p)
    (sec_toB : ∀ (x : QuotientObject J₁ A B d) (W : C₂)
      (p : x.torsor.sheaf.obj.obj (op (i.obj W))),
      (F.obj x).toB W (sec x W p) = β W (x.toB (i.obj W) p))
    (sec_map : ∀ {x y : QuotientObject J₁ A B d} (f : x ⟶ y) (W : C₂)
      (p : x.torsor.sheaf.obj.obj (op (i.obj W))),
      (F.map f).toIso.hom.hom.hom.app (op W) (sec x W p) =
        sec y W (f.toIso.hom.hom.hom.app (op (i.obj W)) p)) :
    ∃ ρ : QuotientObject.pushforward a₀ a₁ c ⋙ F ≅ F ⋙ QuotientObject.pushforward b₀ b₁ c',
      ∀ (x : QuotientObject J₁ A B d) (W : C₂) (p : x.torsor.sheaf.obj.obj (op (i.obj W))),
        (ρ.inv.app x).toIso.hom.hom.hom.app (op W)
            (((F.obj x).torsor.toMap ((abelianSheafToGrpSheaf J₂).map b₀)).hom.app (op W)
              (sec x W p)) =
          sec ((QuotientObject.pushforward a₀ a₁ c).obj x) W
            ((x.torsor.toMap ((abelianSheafToGrpSheaf J₁).map a₀)).hom.app (op (i.obj W)) p) := by
  let P := QuotientObject.pushforward a₀ a₁ c
  let γ (x : QuotientObject J₁ A B d) (X : C₁) (p : x.torsor.sheaf.obj.obj (op X)) :
      (P.obj x).torsor.sheaf.obj.obj (op X) :=
    (x.torsor.toMap ((abelianSheafToGrpSheaf J₁).map a₀)).hom.app (op X) p
  let g (x : QuotientObject J₁ A B d) (W : C₂) (q : (F.obj x).torsor.sheaf.obj.obj (op W)) :
      (F.obj (P.obj x)).torsor.sheaf.obj.obj (op W) :=
    sec (P.obj x) W (γ x (i.obj W) (Function.surjInv (sec_bij x W).2 q))
  have hg (x : QuotientObject J₁ A B d) (W : C₂) (p : x.torsor.sheaf.obj.obj (op (i.obj W))) :
      g x W (sec x W p) = sec (P.obj x) W (γ x (i.obj W) p) :=
    congrArg (fun q => sec (P.obj x) W (γ x (i.obj W) q))
      ((sec_bij x W).1 (Function.surjInv_eq (sec_bij x W).2 _))
  obtain ⟨ρ, hρ⟩ := QuotientObject.exists_pushforward_iso_of_sections b₀ b₁ c' F (P ⋙ F) g
    (fun x W W' r q => by
      obtain ⟨p, rfl⟩ := (sec_bij x W).2 q
      refine (congrArg _ (hg x W p)).trans ((sec_res _ r _).trans ?_)
      refine Eq.trans ?_ ((congrArg (g x W') (sec_res x r p)).trans (hg x W' _)).symm
      exact congrArg _ (NatTrans.naturality_apply
        (x.torsor.toMap ((abelianSheafToGrpSheaf J₁).map a₀)).hom (i.map r).op p).symm)
    (fun x W a q => by
      obtain ⟨p, rfl⟩ := (sec_bij x W).2 q
      obtain ⟨a, rfl⟩ := hα W a
      refine (congrArg (g x W) (sec_smul x W a p).symm).trans ((hg x W _).trans ?_)
      refine Eq.trans ?_ (congrArg₂ (fun s t => abelianSheafToGrpSheafObjEquiv A' (op W)
        (Multiplicative.ofAdd s) • t) (h₀ W a) (hg x W p)).symm
      refine Eq.trans (congrArg _ ?_) (sec_smul _ W _ _)
      refine (Sheaf.Torsor.toMap_smul _ x.torsor _ p).trans (congrArg (· • _) ?_)
      exact abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv a₀ (op (i.obj W))
        (Multiplicative.ofAdd a))
    (fun x W q => by
      obtain ⟨p, rfl⟩ := (sec_bij x W).2 q
      refine (congrArg _ (hg x W p)).trans ((sec_toB _ W _).trans ?_)
      refine Eq.trans (congrArg (β W) (QuotientObject.pushforward_toB_toMap a₀ a₁ c x _ p)) ?_
      exact (h₁ W _).symm.trans (congrArg _ (sec_toB x W p).symm))
    (fun {x y} f W q => by
      obtain ⟨p, rfl⟩ := (sec_bij x W).2 q
      refine (congrArg _ (hg x W p)).trans ((sec_map _ W _).trans ?_)
      refine Eq.trans ?_ ((congrArg (g y W) (sec_map f W p)).trans (hg y W _)).symm
      exact congrArg _ (QuotientObject.pushforward_map_toMap a₀ a₁ c f _ p))
  exact ⟨ρ.symm, fun x W p => (hρ x W (sec x W p)).trans (hg x W p)⟩

end HodgeAtoms.Stack
