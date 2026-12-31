module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w u' v'

set_option backward.isDefEq.respectTransparency false in
/-- Two identifications of sections on an equivalent category which induce
the same scalar action compare the actual sheaves of modules. -/
theorem exists_iso_of_linear_sections_on_equivalence
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {J : GrothendieckTopology D} {R : Sheaf J RingCat.{w}}
    (F : C ⥤ D) [F.IsEquivalence] (L : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (M N : SheafOfModules.{w} R)
    (s : L ≅ F.op ⋙ M.val.presheaf) (t : L ≅ F.op ⋙ N.val.presheaf)
    (h : ∀ (X : Cᵒᵖ) (a : R.obj.obj (F.op.obj X)) (x : L.obj X),
      ∃ y : L.obj X,
        s.hom.app X y = a • (show M.val.obj (F.op.obj X) from s.hom.app X x) ∧
        t.hom.app X y = a • (show N.val.obj (F.op.obj X) from t.hom.app X x)) :
    ∃ e : M ≅ N, ∀ (X : Cᵒᵖ) (x : L.obj X),
      e.hom.val.app (F.op.obj X) (s.hom.app X x) =
        (show N.val.obj (F.op.obj X) from t.hom.app X x) := by
  let U := (CategoryTheory.Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ AddCommGrpCat.{w}).obj F.op
  have : U.IsEquivalence := (F.op.asEquivalence.symm.congrLeft (E := AddCommGrpCat.{w})).isEquivalence_functor
  let V := SheafOfModules.forget.{w} R ⋙ PresheafOfModules.toPresheaf R.obj ⋙ U
  have build (P Q : SheafOfModules.{w} R)
      (i : L ≅ F.op ⋙ P.val.presheaf) (j : L ≅ F.op ⋙ Q.val.presheaf)
      (hij : ∀ (X : Cᵒᵖ) (a : R.obj.obj (F.op.obj X)) (x : L.obj X),
        ∃ y : L.obj X,
          i.hom.app X y = a • (show P.val.obj (F.op.obj X) from i.hom.app X x) ∧
          j.hom.app X y = a • (show Q.val.obj (F.op.obj X) from j.hom.app X x)) :
      ∃ f : P ⟶ Q, i.hom ≫ V.map f = j.hom := by
    let φ : P.val.presheaf ⟶ Q.val.presheaf := U.preimage (X := P.val.presheaf) (Y := Q.val.presheaf) (i.inv ≫ j.hom)
    have he : i.hom ≫ U.map φ = j.hom := by
      dsimp only [φ]
      rw [U.map_preimage, Iso.hom_inv_id_assoc]
    have hv (X : Cᵒᵖ) (x : L.obj X) :
        φ.app (F.op.obj X) (i.hom.app X x) = j.hom.app X x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app he X) x
    have hs (X : Cᵒᵖ) (a : R.obj.obj (F.op.obj X)) (m : P.val.obj (F.op.obj X)) :
        φ.app (F.op.obj X) (a • m) = a • (show Q.val.obj (F.op.obj X) from φ.app _ m) := by
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (i.hom.app X)).2 m
      obtain ⟨y, hy, hz⟩ := hij X a x
      change (show P.val.obj (F.op.obj X) from i.hom.app X x) = m at hx
      subst m
      rw [← hy, hv, hv]
      exact hz
    have linear (Y : Dᵒᵖ) (a : R.obj.obj Y) (m : P.val.obj Y) :
        φ.app Y (a • m) = a • (show Q.val.obj Y from φ.app Y m) := by
      let X := F.op.objPreimage Y
      let f : Y ⟶ F.op.obj X := (F.op.objObjPreimageIso Y).inv
      have : IsIso f := (F.op.objObjPreimageIso Y).isIso_inv
      apply (ConcreteCategory.bijective_of_isIso (Q.val.presheaf.map f)).1
      exact (NatTrans.naturality_apply φ f (a • m)).symm.trans
        ((congrArg (fun z : P.val.obj (F.op.obj X) => φ.app _ z)
          (P.val.map_smul f a m)).trans ((hs X (R.obj.map f a) (P.val.map f m)).trans
          ((congrArg (fun z : Q.val.obj (F.op.obj X) => R.obj.map f a • z)
            (NatTrans.naturality_apply φ f m)).trans (Q.val.map_smul f a (φ.app Y m)).symm)))
    exact ⟨⟨PresheafOfModules.homMk φ linear⟩, he⟩
  obtain ⟨f, hf⟩ := build M N s t h
  obtain ⟨g, hg⟩ := build N M t s (by
    intro X a x
    obtain ⟨y, hy, hz⟩ := h X a x
    exact ⟨y, hz, hy⟩)
  have fg : f ≫ g = 𝟙 M := by
    apply V.map_injective
    rw [V.map_comp, V.map_id, ← cancel_epi s.hom, ← Category.assoc, hf, hg]
    exact (Category.comp_id s.hom).symm
  have gf : g ≫ f = 𝟙 N := by
    apply V.map_injective
    rw [V.map_comp, V.map_id, ← cancel_epi t.hom, ← Category.assoc, hg, hf]
    exact (Category.comp_id t.hom).symm
  exact ⟨⟨f, g, fg, gf⟩, fun X x => ConcreteCategory.congr_hom (NatTrans.congr_app hf X) x⟩

end HodgeAtoms.Stack
