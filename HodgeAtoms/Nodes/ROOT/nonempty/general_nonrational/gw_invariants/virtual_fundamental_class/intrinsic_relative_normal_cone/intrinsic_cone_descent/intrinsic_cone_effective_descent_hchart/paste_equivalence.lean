module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack

namespace HodgeAtoms.IntrinsicConeDescent

universe w

set_option quotPrecheck false

/-- Pasting: a functor into `C ×_N (N ×_X U)` with the expected components is an equivalence. -/
theorem isEquivalence_paste {C N X U : Type*} [Category C] [Category N] [Category X] [Category U]
    {F : C ⥤ N} {P : N ⥤ X} {G : U ⥤ X} {S : C ⥤ X}
    (ov : ∀ c, P.obj (F.obj c) ≅ S.obj c)
    (nov : ∀ {c c'} (f : c ⟶ c'), P.map (F.map f) ≫ (ov c').hom = (ov c).hom ≫ S.map f)
    (L : CategoricalPullback S G ⥤ CategoricalPullback F (CategoricalPullback.π₁ P G))
    (a : ∀ z, (L.obj z).fst ≅ z.fst) (b : ∀ z, (L.obj z).snd.snd ≅ z.snd)
    (na : ∀ {z z'} (f : z ⟶ z'), (L.map f).fst ≫ (a z').hom = (a z).hom ≫ f.fst)
    (nb : ∀ {z z'} (f : z ⟶ z'), (L.map f).snd.snd ≫ (b z').hom = (b z).hom ≫ f.snd)
    (i : ∀ z, F.obj (L.obj z).fst ≅ (L.obj z).snd.fst) (hi : ∀ z, i z = (L.obj z).iso)
    (h : ∀ z, P.map (i z).hom ≫ (L.obj z).snd.iso.hom ≫ G.map (b z).hom =
      P.map (F.map (a z).hom) ≫ (ov z.fst).hom ≫ z.iso.hom) : L.IsEquivalence := by
  have hw : ∀ {z z'} (f : L.obj z ⟶ L.obj z'),
      F.map f.fst ≫ (i z').hom = (i z).hom ≫ f.snd.fst := fun {z z'} f => by
    rw [hi, hi]; exact f.w
  have hw2 : ∀ {z z'} (f : L.obj z ⟶ L.obj z'), P.map f.snd.fst ≫ (L.obj z').snd.iso.hom =
      (L.obj z).snd.iso.hom ≫ G.map f.snd.snd := fun f => f.snd.w
  have : L.Faithful := ⟨fun {z z'} f g hfg => by
    apply CategoricalPullback.hom_ext
    · rw [← cancel_epi (a z).hom, ← na, ← na, hfg]
    · rw [← cancel_epi (b z).hom, ← nb, ← nb, hfg]⟩
  have : L.Full := ⟨fun {z z'} f => by
    have w1' := congrArg P.map (hw f)
    rw [P.map_comp, P.map_comp] at w1'
    have e : S.map ((a z).inv ≫ f.fst ≫ (a z').hom) ≫ z'.iso.hom =
        z.iso.hom ≫ G.map ((b z).inv ≫ f.snd.snd ≫ (b z').hom) := by
      rw [← cancel_epi (ov z.fst).hom, ← cancel_epi (P.map (F.map (a z).hom)),
        ← reassoc_of% (nov ((a z).inv ≫ f.fst ≫ (a z').hom)), ← reassoc_of% (h z)]
      simp only [← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
      simp only [Functor.map_comp, Category.assoc]
      rw [← h z', reassoc_of% w1', reassoc_of% (hw2 f)]
    let p : z ⟶ z' :=
      { fst := (a z).inv ≫ f.fst ≫ (a z').hom, snd := (b z).inv ≫ f.snd.snd ≫ (b z').hom, w := e }
    have q1 : (L.map p).fst = f.fst := by
      rw [← cancel_mono (a z').hom, na]; simp [p]
    have q2 : (L.map p).snd.snd = f.snd.snd := by
      rw [← cancel_mono (b z').hom, nb]; simp [p]
    refine ⟨p, CategoricalPullback.hom_ext q1 (CategoricalPullback.hom_ext ?_ q2)⟩
    rw [← cancel_epi (i z).hom, ← hw, ← hw, q1]⟩
  have : L.EssSurj := ⟨fun y => by
    let j : F.obj y.fst ≅ y.snd.fst := y.iso
    let z : CategoricalPullback S G :=
      { fst := y.fst
        snd := y.snd.snd
        iso := (ov y.fst).symm ≪≫ P.mapIso j ≪≫ y.snd.iso }
    have hz' : (ov z.fst).hom ≫ z.iso.hom = P.map j.hom ≫ y.snd.iso.hom := by simp [z]
    have hz := h z
    rw [hz'] at hz
    have c1 : P.map ((i z).inv ≫ F.map (a z).hom ≫ j.hom) ≫ y.snd.iso.hom =
        (L.obj z).snd.iso.hom ≫ G.map (b z).hom := by
      rw [← cancel_epi (P.map (i z).hom), hz, ← P.map_comp_assoc, Iso.hom_inv_id_assoc,
        P.map_comp_assoc]
    let k : (L.obj z).snd ≅ y.snd :=
      CategoricalPullback.mkIso ((i z).symm ≪≫ F.mapIso (a z) ≪≫ j) (b z) c1
    have c2 : F.map (a z).hom ≫ j.hom = (i z).hom ≫ k.hom.fst := by simp [k]
    refine ⟨z, ⟨CategoricalPullback.mkIso (a z) k ?_⟩⟩
    rw [hi] at c2
    exact c2⟩
  exact {}

set_option backward.isDefEq.respectTransparency false in
/-- The pasting comparison `C ×_X U ⟶ C ×_N (N ×_X U)` is a fibrewise equivalence. -/
theorem isEquivalence_paste_app {C N X U : SchPseudofunctor.{w}} (φ : C ⟶ N) (πN : N ⟶ X)
    (πC : C ⟶ X) (t : U ⟶ X) (ov : φ ≫ πN ≅ πC) (b : LocallyDiscrete Scheme.{w}ᵒᵖ) :
    let cell := associator (TauCeti.Stack.twoFiberProduct.fst.{w + 1, w} πC t) φ πN ≪≫
      whiskerLeftIso _ ov ≪≫ twoFibreProductComm.{w, w + 1} πC t
    ((TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} φ
      (TauCeti.Stack.twoFiberProduct.fst.{w + 1, w} πN t)
      (TauCeti.Stack.twoFiberProduct.fst.{w + 1, w} πC t)
      (TauCeti.Stack.twoFiberProduct.lift.{w + 1, w} πN t _ _ cell)
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{w + 1, w} πN t _ _ cell).symm).app
        b).toFunctor.IsEquivalence := by
  intro cell
  exact isEquivalence_paste (F := (φ.app b).toFunctor) (P := (πN.app b).toFunctor)
    (G := (t.app b).toFunctor) (S := (πC.app b).toFunctor)
    (fun c => (Cat.Hom.toNatIso (Iso.mk (ov.hom.as.app b) (ov.inv.as.app b)
      (congrArg (fun k => k.as.app b) ov.hom_inv_id)
      (congrArg (fun k => k.as.app b) ov.inv_hom_id))).app c)
    (fun f => (ov.hom.as.app b).toNatTrans.naturality f) _
    (fun z => Iso.refl _) (fun z => Iso.refl _)
    (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun f => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun z => Iso.refl _) (fun z => Iso.ext rfl)
    (fun z => by
      change (πN.app b).toFunctor.map (𝟙 _) ≫ (𝟙 _ ≫ (ov.hom.as.app b).toNatTrans.app z.fst ≫
        z.iso.hom) ≫ (t.app b).toFunctor.map (𝟙 _) =
        (πN.app b).toFunctor.map ((φ.app b).toFunctor.map (𝟙 _)) ≫
          (ov.hom.as.app b).toNatTrans.app z.fst ≫ z.iso.hom
      refine ((congrArg₂ (· ≫ ·) (CategoryTheory.Functor.map_id _ _) (congrArg₂ (· ≫ ·) (Category.id_comp _)
        (CategoryTheory.Functor.map_id _ _))).trans ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
      exact ((congrArg (· ≫ _) ((congrArg _ (CategoryTheory.Functor.map_id _ _)).trans (CategoryTheory.Functor.map_id _ _))).trans
        (Category.id_comp _)).symm)

/-- A fibrewise equivalence followed by the inverse of an equivalence `e` is an equivalence over
the target of `e`. -/
theorem exists_equivalence_over_of_fibrewise {P D Q M : SchPseudofunctor.{w}}
    (F : D ⟶ P) (hF : ∀ b : LocallyDiscrete Scheme.{w}ᵒᵖ, (F.app b).toFunctor.IsEquivalence)
    (e : Bicategory.Equivalence Q P) (b : P ⟶ M) (g : Q ⟶ M) (θ : e.hom ≫ b ≅ g)
    (Ψ : D ⟶ M) (σ : F ≫ b ≅ Ψ) :
    ∃ E : Bicategory.Equivalence D Q, Nonempty (E.hom ≫ g ≅ Ψ) := by
  refine ⟨(@Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ _ hF).trans e.symm, ⟨?_⟩⟩
  exact associator _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso e.inv θ.symm ≪≫
    (associator _ _ _).symm ≪≫ whiskerRightIso e.counit _ ≪≫ leftUnitor _) ≪≫ σ

end HodgeAtoms.IntrinsicConeDescent
