module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section
open CategoryTheory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- The cone identity for the map changing a section identifies the pasted
squares after inserting the unit on the second projection. -/
theorem affineObstruction_change_cell {V : Type*} [Bicategory V]
    {U T S Y Z : V} {q : U ⟶ S} {p a : T ⟶ U}
    {d b : Z ⟶ T} {l : Y ⟶ U} {r : Y ⟶ T} {m : Z ⟶ Y}
    (ε : a ≫ q ≅ p ≫ q) (c : d ≫ p ≅ b ≫ p)
    (e : l ≫ q ≅ r ≫ p ≫ q) (lm : m ≫ l ≅ d ≫ a) (rm : m ≫ r ≅ b)
    (h : lm.hom ▷ q ≫ ((α_ d a q) ≪≫ Bicategory.whiskerLeftIso d ε ≪≫
      (α_ d p q).symm ≪≫ Bicategory.whiskerRightIso c q ≪≫ (α_ b p q)).hom =
      (α_ m l q).hom ≫ m ◁ e.hom ≫ (α_ m r (p ≫ q)).inv ≫ rm.hom ▷ (p ≫ q)) :
    Bicategory.whiskerRightIso lm q ≪≫
      ((α_ d a q) ≪≫ Bicategory.whiskerLeftIso d ε ≪≫
       (α_ d p q).symm ≪≫ Bicategory.whiskerRightIso c q ≪≫ (α_ b p q)) =
    ((α_ m l q) ≪≫ Bicategory.whiskerLeftIso m e ≪≫ (α_ m r (p ≫ q)).symm ≪≫
      Bicategory.whiskerRightIso (rm ≪≫ (ρ_ b).symm) (p ≫ q) ≪≫ (α_ b (𝟙 T) (p ≫ q))) ≪≫
      Bicategory.whiskerLeftIso b (λ_ (p ≫ q)) := by
  apply Iso.ext
  rw [Iso.trans_hom, Bicategory.whiskerRightIso_hom, h]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  bicategory

end HodgeAtoms.Stack
