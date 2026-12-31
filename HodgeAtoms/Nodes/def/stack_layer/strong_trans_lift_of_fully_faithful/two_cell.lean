module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Lifting 2-cells along a fully faithful transformation -/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v v' w w'

set_option backward.isDefEq.respectTransparency false

/-- An isomorphism between the composites of two strong transformations with a componentwise fully
faithful one is the image of an isomorphism between the two transformations. -/
theorem exists_iso_of_postcomp_iso {B : Type u} [Bicategory.{v', v} B]
    {F G H : B ⥤ᵖ Cat.{w', w}} (L : G ⟶ H)
    (hL : ∀ a, (L.app a).toFunctor.FullyFaithful)
    (η θ : F ⟶ G) (e : η ≫ L ≅ θ ≫ L) :
    ∃ ε : η ≅ θ, ∀ (a : B) (x : F.obj a),
      (L.app a).toFunctor.map ((ε.hom.as.app a).toNatTrans.app x) =
        (e.hom.as.app a).toNatTrans.app x := by
  have hinv (a : B) (x : F.obj a) : (e.hom.as.app a).toNatTrans.app x ≫
      (e.inv.as.app a).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.as.app a).toNatTrans.app x) e.hom_inv_id
  have hinv' (a : B) (x : F.obj a) : (e.inv.as.app a).toNatTrans.app x ≫
      (e.hom.as.app a).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.as.app a).toNatTrans.app x) e.inv_hom_id
  let k (a : B) (x : F.obj a) : (η.app a).toFunctor.obj x ≅ (θ.app a).toFunctor.obj x :=
    (hL a).preimageIso ⟨(e.hom.as.app a).toNatTrans.app x, (e.inv.as.app a).toNatTrans.app x,
      hinv a x, hinv' a x⟩
  have hk (a : B) (x : F.obj a) : (L.app a).toFunctor.map (k a x).hom =
      (e.hom.as.app a).toNatTrans.app x := (hL a).map_preimage _
  let m (a : B) : η.app a ≅ θ.app a := Cat.Hom.isoMk (NatIso.ofComponents (k a) (by
    intro x y f
    apply (hL a).map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hk, hk]
    exact (e.hom.as.app a).toNatTrans.naturality f))
  have hm (a : B) (x : F.obj a) : (L.app a).toFunctor.map ((m a).hom.toNatTrans.app x) =
      (e.hom.as.app a).toNatTrans.app x := hk a x
  refine ⟨Pseudofunctor.StrongTrans.isoMk m ?_, fun a x => hk a x⟩
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  apply (hL b).map_injective
  have hnat := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app x) (e.hom.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    CategoryTheory.Functor.map_comp]
  rw [hm b ((F.map f).toFunctor.obj x)]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app] at hnat
  have hΩ : (L.app b).toFunctor.map ((G.map f).toFunctor.map ((m a).hom.toNatTrans.app x)) ≫
      (L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj x) =
      (L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (H.map f).toFunctor.map ((e.hom.as.app a).toNatTrans.app x) := by
    have h := ((L.naturality f).hom.toNatTrans).naturality ((m a).hom.toNatTrans.app x)
    simp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map, hm a x] at h
    exact h
  have : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj x)) :=
    ⟨(L.naturality f).inv.toNatTrans.app _,
      Cat.Hom.hom_inv_id_toNatTrans_app (L.naturality f) _,
      Cat.Hom.inv_hom_id_toNatTrans_app (L.naturality f) _⟩
  apply (cancel_mono ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj x))).mp
  simp only [Category.assoc] at hnat ⊢
  rw [hΩ]
  exact hnat

end HodgeAtoms
