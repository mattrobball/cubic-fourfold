module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Localization.SheavesOverRepresentable
public import Mathlib.CategoryTheory.Equivalence

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

/-- Restricting to the fibres over a represented presheaf, then along an
equivalence with the slice, detects and extends maps into any presheaf. -/
@[blueprint "stack_direct_image_chart_fibers"]
theorem chartFiberHom_bijective {C D : Type w} [Category.{w} C] [Category.{w} D]
    {U : C} (E : D ⥤ Over U) [E.IsEquivalence]
    {P A H : Cᵒᵖ ⥤ Type w} (ρ : yoneda.obj U ⟶ A) [IsIso ρ] (φ : P ⟶ A)
    {Q : Dᵒᵖ ⥤ Type w} (q : Q ⟶ E.op ⋙ (Over.forget U).op ⋙ P)
    (hq : ∀ (W : D) (x : Q.obj (op W)),
      φ.app (op (E.obj W).left) (q.app (op W) x) =
        ρ.app (op (E.obj W).left) (E.obj W).hom)
    (hb : ∀ (W : D) (y : P.obj (op (E.obj W).left)),
      φ.app (op (E.obj W).left) y = ρ.app (op (E.obj W).left) (E.obj W).hom →
        ∃! x : Q.obj (op W), q.app (op W) x = y) :
    Function.Bijective (fun t : P ⟶ H =>
      q ≫ Functor.whiskerLeft E.op (Functor.whiskerLeft (Over.forget U).op t)) := by
  let T : Over (yoneda.obj U) := Over.mk (φ ≫ inv ρ)
  let G := Stacks.CategoryTheory.OverShriek.fiber (𝟙 (yoneda.obj U)) T.hom
  let i : Q ⟶ E.op ⋙ G :=
    { app := fun W => ↾fun x => ⟨q.app W x, by
        change (inv ρ).app _ (φ.app _ (q.app W x)) = (E.obj W.unop).hom
        exact (congrArg ((inv ρ).app (op (E.obj W.unop).left)) (hq W.unop x)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id ρ) _) _)⟩
      naturality := by
        intro W W' a
        refine ConcreteCategory.hom_ext (CC := fun X => X) _ _ (fun x => ?_)
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (CC := fun X => X) (q.naturality a) x }
  have hi : ∀ W, IsIso (i.app W) := by
    rintro ⟨W⟩
    apply (CategoryTheory.isIso_iff_bijective _).2
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨y, hy⟩
    have he : φ.app (op (E.obj W).left) y = ρ.app (op (E.obj W).left) (E.obj W).hom := by
      change (inv ρ).app _ (φ.app _ y) = (E.obj W).hom at hy
      rw [← hy]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id ρ) _) _).symm
    obtain ⟨x, hx, hu⟩ := hb W y he
    exact ⟨x, Subtype.ext hx, fun z hz => hu z (congrArg Subtype.val hz)⟩
  have : IsIso i := NatIso.isIso_of_isIso_app i
  let c : Stacks.CategoryTheory.OverShriek.presheaf G ≅ P :=
    (Over.forget _).mapIso (Stacks.CategoryTheory.OverShriek.presheafCounitIso.app T)
  let L := (Functor.whiskeringLeft Dᵒᵖ (Over U)ᵒᵖ (Type w)).obj E.op
  let e := (Iso.homCongr c.symm (Iso.refl H)).trans
    ((Stacks.CategoryTheory.OverShriek.homEquiv G H).trans
      ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans
        (Iso.homCongr (asIso i).symm (Iso.refl _))))
  have he : (fun t : P ⟶ H => q ≫ Functor.whiskerLeft E.op (Functor.whiskerLeft (Over.forget U).op t)) =
      ⇑e := by
    funext t
    ext W x
    rfl
  rw [he]
  exact e.bijective

end HodgeAtoms.Stack
