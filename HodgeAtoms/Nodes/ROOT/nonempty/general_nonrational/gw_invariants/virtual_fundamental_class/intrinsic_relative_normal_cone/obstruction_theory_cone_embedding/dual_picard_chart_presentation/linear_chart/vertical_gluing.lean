module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Groupoid

public section
open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- The gluing equation for a marked chart has a fibre isomorphism solution
as soon as the required total comparison lies over the identity. -/
theorem chartVerticalGluing {C B : Type*} [Category* C] [Category* B]
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) [∀ U, IsGroupoid (H.obj U)]
    (j : H.CoGrothendieck ⥤ B) [j.Full] [j.Faithful]
    (c : C) (x y : H.obj ⟨op c⟩) {L R : B}
    (a : L ≅ j.obj ⟨c, x⟩) (b : j.obj ⟨c, y⟩ ≅ R) (e : L ≅ R)
    (h : (j.preimage (a.inv ≫ e.hom ≫ b.inv)).base = 𝟙 c) :
    ∃ ξ : x ≅ y, a.hom ≫ j.map ((Pseudofunctor.CoGrothendieck.ι H c).map ξ.hom) ≫ b.hom =
      e.hom := by
  have key : ∀ (m : (⟨c, x⟩ : H.CoGrothendieck) ⟶ ⟨c, y⟩), m.base = 𝟙 c →
      ∃ ψ : x ⟶ y, (Pseudofunctor.CoGrothendieck.ι H c).map ψ = m := by
    rintro ⟨mb, mf⟩ hb
    obtain rfl : mb = 𝟙 c := hb
    refine ⟨mf ≫ (H.mapId ⟨op c⟩).hom.toNatTrans.app _,
      Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_⟩
    change (mf ≫ _) ≫ _ = mf ≫ 𝟙 _
    refine (Category.assoc _ _ _).trans (congrArg (mf ≫ ·) ?_)
    exact congrArg (fun k => k.toNatTrans.app y) (H.mapId ⟨op c⟩).hom_inv_id
  obtain ⟨ψ, hψ⟩ := key _ h
  refine ⟨asIso ψ, ?_⟩
  have hm : j.map ((Pseudofunctor.CoGrothendieck.ι H c).map ψ) =
      a.inv ≫ e.hom ≫ b.inv :=
    (congrArg j.map hψ).trans (j.map_preimage _)
  exact (congrArg (fun m => a.hom ≫ m ≫ b.hom) hm).trans (by
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc])

end HodgeAtoms.Stack
