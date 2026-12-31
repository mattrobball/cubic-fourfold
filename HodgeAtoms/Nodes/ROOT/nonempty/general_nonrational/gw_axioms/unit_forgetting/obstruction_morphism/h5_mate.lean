module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
import StacksFrontier.CategoryTheory.Adjunction.ConjugateCompTransfer

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- For a triangle the base-change mate factors through the adjunction unit
of the intervening functor and the canonical comparison of right adjoints. -/
theorem contractionMate_eq_unit
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L₁ : C ⥤ D} {L₂ : D ⥤ E} {L : C ⥤ E}
    {q : D ⥤ C} {R : E ⥤ D} {p : E ⥤ C}
    (aq : L₁ ⊣ q) (a : L₂ ⊣ R) (ap : L ⊣ p)
    (m : L₁ ⋙ L₂ ≅ L) (X : D) :
    let c := Adjunction.rightAdjointUniq ((aq.comp a).ofNatIsoLeft m) ap
    let φ : 𝟭 C ⋙ L ⟶ L₁ ⋙ L₂ := (Functor.leftUnitor L).hom ≫ m.inv
    (mateEquiv aq ap φ).app X = q.map (a.unit.app X) ≫ c.hom.app (L₂.obj X) := by
  intro c φ
  have h : (mateEquiv aq ap φ).app X =
      ap.homEquiv (q.obj X) (L₂.obj X) (m.inv.app _ ≫ L₂.map (aq.counit.app X)) := by
    apply (ap.homEquiv (q.obj X) (L₂.obj X)).symm.injective
    rw [Equiv.symm_apply_apply]
    refine (mateEquiv_counit aq ap φ X).trans ?_
    exact congrArg (fun f => f ≫ L₂.map (aq.counit.app X))
      (Category.id_comp (m.inv.app (q.obj X)))
  rw [h]
  conv_lhs =>
    rw [Stacks.CategoryTheory.eq_ofNatIsoRight_rightAdjointUniq
      ((aq.comp a).ofNatIsoLeft m) ap]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_ofNatIsoLeft_apply,
    Iso.hom_inv_id_app_assoc, Adjunction.comp_homEquiv, Equiv.trans_apply,
    a.homEquiv_unit, a.unit_naturality, aq.homEquiv_naturality_right, aq.homEquiv_unit,
    aq.right_triangle_components, Category.id_comp]

end HodgeAtoms.Stack
