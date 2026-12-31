module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v w v₁ u₁

section Lift

variable {C : Type u₁} [Category.{v₁} C] {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  (f : F ⟶ G) (g : H ⟶ G) {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}

set_option backward.isDefEq.respectTransparency false in
/-- The strong transformation `K ⟶ F ×_G H` given by `A : K ⟶ F`, `B : K ⟶ H` and an invertible
modification `θ : A ≫ f ≅ B ≫ g`: `k ↦ (A k, B k, θ_k)`. -/
private def twoFibreLift (A : K ⟶ F) (B : K ⟶ H) (θ : A ≫ f ≅ B ≫ g) :
    K ⟶ TauCeti.Stack.twoFiberProduct.{w, v} f g :=
  TauCeti.Stack.twoFiberProduct.lift.{w, v} f g A B θ

end Lift

section IsoMap

variable {C : Type u₁} [Category.{v₁} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
  {f g : F ⟶ G}

/-- For `e : f ≅ g`, the strong transformation `F ×_{g,G,g} F ⟶ F ×_{f,G,f} F`,
`(x, y, φ) ↦ (x, y, e_x ≫ φ ≫ e_y⁻¹)`. -/
private def isoFibreMap (e : f ≅ g) :
    TauCeti.Stack.twoFiberProduct.{w, v} g g ⟶ TauCeti.Stack.twoFiberProduct.{w, v} f f :=
  twoFibreLift f f (TauCeti.Stack.twoFiberProduct.fst g g) (TauCeti.Stack.twoFiberProduct.snd g g)
    (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst g g) e ≪≫ twoFibreProductComm g g ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd g g) e.symm)

/-- The composite of the maps of `e.symm` and of `e` is isomorphic to the identity. -/
private def isoFibreMapCancel (e : f ≅ g) : isoFibreMap e.symm ≫ isoFibreMap e ≅ 𝟙 _ :=
  have hi : ∀ (b : LocallyDiscrete Cᵒᵖ) (z : F.obj b),
      (e.hom.as.app b).toNatTrans.app z ≫ (e.inv.as.app b).toNatTrans.app z = 𝟙 _ :=
    fun b z => congrArg (fun (t : f ⟶ f) => (t.as.app b).toNatTrans.app z) e.hom_inv_id
  Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (CategoricalPullback.mkNatIso (Iso.refl _) (Iso.refl _) (by
      ext x
      change (f.app b).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ ((e.hom.as.app b).toNatTrans.app x.fst ≫
          ((e.inv.as.app b).toNatTrans.app x.fst ≫ x.iso.hom ≫
            (e.hom.as.app b).toNatTrans.app x.snd) ≫
          (e.inv.as.app b).toNatTrans.app x.snd) ≫ 𝟙 _ ≫ (f.app b).toFunctor.map (𝟙 _)
      simp [reassoc_of% hi]
      erw [hi, Category.comp_id])))
    (by
      intro a b u
      ext x
      apply CategoricalPullback.hom_ext
      · change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
          (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (F.map u).toFunctor.map (𝟙 _)
        simp
      · change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ =
          (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (F.map u).toFunctor.map (𝟙 _)
        simp)

end IsoMap

/-- Separatedness (a proper relative diagonal, with invertible 2-morphisms to the identity on each
projection compatible with the comparison 2-morphism) is invariant under invertible
2-morphisms: if `f ≅ g : A ⟶ Z` and `g` is separated, so is `f`. -/
@[blueprint "reduced_image.factor_proper_separated.iso_transport"]
theorem properDiagonal_of_iso {A Z : StackInGroupoids.{u}}
    {f g : A.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (e : f ≅ g)
    (hg : ∃ (δ : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} g g)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g g ≅ 𝟙 A.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g g ≅ 𝟙 A.toSchPseudofunctor),
      eA.hom ▷ g = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g g) g).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} g g).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g g) g).inv ≫ eB.hom ▷ g ∧
      IsProperStack δ) :
    ∃ (δ : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f f)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f ≅ 𝟙 A.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f ≅ 𝟙 A.toSchPseudofunctor),
      eA.hom ▷ f = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) f).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} f f).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) f).inv ≫ eB.hom ▷ f ∧
      IsProperStack δ := by
  obtain ⟨δ, eA, eB, hcomp, hprop⟩ := hg
  let Φ := isoFibreMap.{u, u + 1} e
  let Ψ := isoFibreMap.{u, u + 1} e.symm
  let φA : Φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g g :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u
        ext k
        change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g g).naturality u).hom.toNatTrans.app k =
          (𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g g).naturality u).hom.toNatTrans.app k ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (A.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
        simp)
  let φB : Φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f ≅ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g g :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u
        ext k
        change 𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g g).naturality u).hom.toNatTrans.app k =
          (𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g g).naturality u).hom.toNatTrans.app k ≫
            𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (A.toSchPseudofunctor.map u).toFunctor.map (𝟙 _)
        simp)
  refine ⟨δ ≫ Φ, α_ δ Φ _ ≪≫ Bicategory.whiskerLeftIso δ φA ≪≫ eA,
    α_ δ Φ _ ≪≫ Bicategory.whiskerLeftIso δ φB ≪≫ eB, ?_, ?_⟩
  · ext b a
    have h := congrArg (fun t => (t.as.app b).toNatTrans.app a) hcomp
    change (g.app b).toFunctor.map ((eA.hom.as.app b).toNatTrans.app a) =
      𝟙 _ ≫ ((δ.app b).toFunctor.obj a).iso.hom ≫ 𝟙 _ ≫
        (g.app b).toFunctor.map ((eB.hom.as.app b).toNatTrans.app a) at h
    change (f.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ (eA.hom.as.app b).toNatTrans.app a) =
      𝟙 _ ≫ ((e.hom.as.app b).toNatTrans.app _ ≫ ((δ.app b).toFunctor.obj a).iso.hom ≫
        (e.inv.as.app b).toNatTrans.app _) ≫ 𝟙 _ ≫
        (f.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ (eB.hom.as.app b).toNatTrans.app a)
    have key : ∀ {y₁ y₂ z : A.toSchPseudofunctor.obj b} (XA : y₁ ⟶ z) (XB : y₂ ⟶ z)
        (φ : (g.app b).toFunctor.obj y₁ ⟶ (g.app b).toFunctor.obj y₂),
        (g.app b).toFunctor.map XA = 𝟙 _ ≫ φ ≫ 𝟙 _ ≫ (g.app b).toFunctor.map XB →
        (f.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ XA) =
          𝟙 _ ≫ ((e.hom.as.app b).toNatTrans.app y₁ ≫ φ ≫ (e.inv.as.app b).toNatTrans.app y₂) ≫
            𝟙 _ ≫ (f.app b).toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ XB) := by
      intro y₁ y₂ z XA XB φ hφ
      have hi : (e.hom.as.app b).toNatTrans.app z ≫ (e.inv.as.app b).toNatTrans.app z = 𝟙 _ :=
        congrArg (fun (t : f ⟶ f) => (t.as.app b).toNatTrans.app z) e.hom_inv_id
      have nA := (e.hom.as.app b).toNatTrans.naturality XA
      have nB := (e.inv.as.app b).toNatTrans.naturality XB
      simp only [Category.id_comp] at hφ ⊢
      calc (f.app b).toFunctor.map XA
          = (f.app b).toFunctor.map XA ≫ (e.hom.as.app b).toNatTrans.app z ≫
              (e.inv.as.app b).toNatTrans.app z := by rw [hi, Category.comp_id]
        _ = (e.hom.as.app b).toNatTrans.app y₁ ≫ (g.app b).toFunctor.map XA ≫
              (e.inv.as.app b).toNatTrans.app z := by rw [reassoc_of% nA]
        _ = (e.hom.as.app b).toNatTrans.app y₁ ≫ φ ≫
              (e.inv.as.app b).toNatTrans.app y₂ ≫ (f.app b).toFunctor.map XB := by
            rw [hφ, Category.assoc, nB]
        _ = _ := by simp only [Category.assoc]
    exact key _ _ _ h
  · have hk : ∀ b : Scheme.{u}ᵒᵖ, (Φ.app ⟨b⟩).toFunctor.Full ∧ (Φ.app ⟨b⟩).toFunctor.Faithful := fun b => by
      let E : CategoryTheory.Equivalence _ _ := CategoryTheory.Equivalence.mk
        (Φ.app ⟨b⟩).toFunctor (Ψ.app ⟨b⟩).toFunctor
        (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp (isoFibreMapCancel.{u, u + 1} e.symm) ⟨b⟩)).symm
        (Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp (isoFibreMapCancel.{u, u + 1} e) ⟨b⟩))
      exact ⟨(inferInstance : E.functor.Full), (inferInstance : E.functor.Faithful)⟩
    have hGf : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f f) := fun T =>
      twoFibreProduct_isGroupoid.{u, u + 1} f f hprop.1 hprop.1 T
    exact isRepresentableWith_comp_of_section _ δ Φ Ψ hk (isoFibreMapCancel.{u, u + 1} e) hGf hprop

end HodgeAtoms.Stack
