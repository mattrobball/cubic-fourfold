module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EqToHom

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe v w

/-- A comparison over the identity conjugates two vertical loops if it does so on fibres. -/
theorem vertical_conjugation_of_fiber_heq {C : Type*} [Category* C]
    {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w}} {Y L L' : Z.CoGrothendieck}
    (m : Y ⟶ Y) (l : L ⟶ L) (c : Y ≅ L') (e : L' = L)
    (hc : ∃ h, c.hom.base = eqToHom h) (hm : m.base = 𝟙 _) (hl : l.base = 𝟙 _)
    (hf : HEq (c.inv ≫ m ≫ c.hom).fiber l.fiber) :
    ∃ d : Y ≅ L, (∃ h, d.hom.base = eqToHom h) ∧ d.inv ≫ m ≫ d.hom = l := by
  subst L
  refine ⟨c, hc, ?_⟩
  have h : c.inv.base ≫ c.hom.base = 𝟙 L'.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base c.inv_hom_id
  have hb : (c.inv ≫ m ≫ c.hom).base = l.base := by
    change c.inv.base ≫ m.base ≫ c.hom.base = l.base
    rw [hm, Category.id_comp, h, hl]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
  apply eq_of_heq
  exact (heq_comp_eqToHom_iff _ _ _).mpr hf

end HodgeAtoms.Stack
