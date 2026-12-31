module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.Grp.Ulift

public section

set_option autoImplicit false
open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- A commutative comparison of presheaf maps by isomorphisms of sections
identifies local lifts, also after transport along an isomorphism of test objects. -/
theorem imageSieve_iff_of_section_comparison
    {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A₀ A₁ : Cᵒᵖ ⥤ AddCommGrpCat.{0}} {B₀ B₁ : Dᵒᵖ ⥤ AddCommGrpCat.{1}}
    (δ : A₀ ⟶ A₁) (d : B₀ ⟶ B₁)
    (e₀ : A₀ ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ G.op ⋙ B₀)
    (e₁ : A₁ ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ G.op ⋙ B₁)
    (hδ : Functor.whiskerRight δ AddCommGrpCat.uliftFunctor.{1} ≫ e₁.hom =
      e₀.hom ≫ Functor.whiskerLeft G.op d)
    {x y : C} {W : D} (κ : W ≅ G.obj x) (θ : y ⟶ x) (m : A₁.obj (op x)) :
    Presheaf.imageSieve d (B₁.map κ.hom.op (e₁.hom.app (op x) (ULift.up m)))
      (G.map θ ≫ κ.inv) ↔
      ∃ a : A₀.obj (op y), δ.app (op y) a = A₁.map θ.op m := by
  have hv : B₁.map (G.map θ ≫ κ.inv).op (B₁.map κ.hom.op (e₁.hom.app (op x) (ULift.up m))) =
      e₁.hom.app (op y) (ULift.up (A₁.map θ.op m)) := by
    rw [← ConcreteCategory.comp_apply, ← B₁.map_comp, ← op_comp, Category.assoc, κ.inv_hom_id,
      Category.comp_id]
    exact (ConcreteCategory.congr_hom (e₁.hom.naturality θ.op) (ULift.up m)).symm
  have hd (a : A₀.obj (op y)) : d.app (op (G.obj y)) (e₀.hom.app (op y) (ULift.up a)) =
      e₁.hom.app (op y) (ULift.up (δ.app (op y) a)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hδ (op y)) (ULift.up a)).symm
  change (∃ b : B₀.obj (op (G.obj y)), d.app _ b = B₁.map (G.map θ ≫ κ.inv).op _) ↔ _
  rw [hv]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨⟨a⟩, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e₀.hom.app (op y))).surjective b
    rw [hd] at hb
    exact ⟨a, congrArg ULift.down ((ConcreteCategory.bijective_of_isIso (e₁.hom.app (op y))).injective hb)⟩
  · rintro ⟨a, ha⟩
    exact ⟨e₀.hom.app (op y) (ULift.up a), (hd a).trans (by rw [ha])⟩

end HodgeAtoms.Stack
