module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

/-! # Representing a 2-fibre product by a scheme through a relation between points

A relation between objects of the fibres of `F ×_G h_T` and maps to a scheme `C` which is
functional, injective on isomorphism classes, surjective and compatible with restriction
identifies the 2-fibre product with `C`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A thin 2-fibre product whose isomorphism classes are matched with the points of a scheme `C`
by a relation compatible with restriction is represented by `C`. -/
@[blueprint "space_rep_of_point_relation"]
theorem SpaceRep.exists_yoneda_of_pointRelation
    {X G : SchPseudofunctor.{0}} {π : X.StrongTrans G} {T : Scheme.{0}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (C : Scheme.{0})
    (Rel : ∀ (W : Scheme.{0}),
      CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor → (W ⟶ C) → Prop)
    (ex : ∀ W z, ∃ l, Rel W z l)
    (uniq : ∀ (W : Scheme.{0}) (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l l' : W ⟶ C), Rel W z l → Rel W z l' → l = l')
    (congr : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), (z ⟶ z') → Rel W z l → Rel W z' l)
    (inj : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l → Rel W z' l → Nonempty (z ≅ z'))
    (res : ∀ (W V : Scheme.{0}) (v : V ⟶ W)
      (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l →
      Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v.op).obj z) (v ≫ l))
    (surj : ∀ W (l : W ⟶ C), ∃ z, Rel W z l)
    (thin : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (f g : z ⟶ z'), f = g) :
    ∃ R : SpaceRep π t, R.space = yoneda.obj C := by
  have hk : ∀ (W : Scheme.{0}) (l : W ⟶ C), ∃ z, Rel W z l := surj
  choose k hk using hk
  let E : ∀ b : Scheme.{0}ᵒᵖ,
      (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨b⟩ ⥤
        CategoricalPullback (π.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun M => k b.unop (pt (yoneda.obj C) (T := b.unop) M)
      map := fun {M N} φ => eqToHom (congrArg (k b.unop) (hom_eq (yoneda.obj C) (T := b.unop) φ))
      map_id := fun M => rfl
      map_comp := fun φ ψ => (eqToHom_trans _ _).symm }
  have hsub : ∀ (b : Scheme.{0}ᵒᵖ)
      (M N : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨b⟩), Subsingleton (M ⟶ N) := by
    intro b M N
    infer_instance
  have hobj : ∀ (b : Scheme.{0}ᵒᵖ)
      (M N : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨b⟩),
      pt (yoneda.obj C) (T := b.unop) M = pt (yoneda.obj C) (T := b.unop) N → M = N := by
    intro b M N h
    exact (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C) b).injective h
  have hE : ∀ b, (E b).IsEquivalence := by
    intro b
    have : (E b).Faithful := ⟨fun _ => (hsub b _ _).elim _ _⟩
    have : (E b).Full := by
      refine ⟨fun {M N} ψ => ?_⟩
      have h : pt (yoneda.obj C) (T := b.unop) M = pt (yoneda.obj C) (T := b.unop) N :=
        uniq _ _ _ _ (congr _ _ _ _ ψ (hk b.unop _)) (hk b.unop _)
      obtain rfl := hobj b M N h
      exact ⟨𝟙 _, thin _ _ _ _ _⟩
    have : (E b).EssSurj := by
      refine ⟨fun z => ?_⟩
      obtain ⟨l, hl⟩ := ex b.unop z
      refine ⟨(Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C) b).symm l, ?_⟩
      have h : pt (yoneda.obj C) (T := b.unop)
          ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C) b).symm l) = l :=
        (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C) b).apply_symm_apply l
      refine inj _ _ _ _ ?_ hl
      change Rel b.unop (k b.unop _) l
      rw [h]
      exact hk b.unop l
    exact { }
  have hnat : ∀ {b b' : Scheme.{0}ᵒᵖ} (v : b ⟶ b')
      (M : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨b⟩),
      Nonempty ((E b').obj
          (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).map v.toLoc).toFunctor.obj M) ≅
        (TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v).obj ((E b).obj M)) := by
    intro b b' v M
    have h : pt (yoneda.obj C) (T := b'.unop)
        (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).map v.toLoc).toFunctor.obj M) =
        v.unop ≫ pt (yoneda.obj C) (T := b.unop) M :=
      Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{1} (P := yoneda.obj C) v.toLoc M
    refine inj _ _ _ (v.unop ≫ pt (yoneda.obj C) (T := b.unop) M) ?_
      (res _ _ v.unop _ _ (hk b.unop _))
    change Rel b'.unop (k b'.unop _) _
    rw [h]
    exact hk b'.unop _
  refine ⟨{ space := yoneda.obj C
            isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj C
            equiv := E
            isEquivalence := hE
            naturality := fun {b b'} v => NatIso.ofComponents (fun M => (hnat v M).some) ?_ }, rfl⟩
  intro M N φ
  obtain rfl := hobj b M N (hom_eq (yoneda.obj C) (T := b.unop) φ)
  obtain rfl : φ = 𝟙 M := (hsub b M M).elim _ _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

end HodgeAtoms.Stack
