module

public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

public noncomputable section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map mapCompIso)
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
universe u v

/-- On total categories the square defining a two-fibre product
commutes via an isomorphism vertical over the indexing category. -/
theorem twoFiberProduct_total_vertical {C : Type*} [Category* C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max u v}}
    (p : F ⟶ H) (q : G ⟶ H) :
    ∃ i : map (fst p q) ⋙ map p ≅ map (snd p q) ⋙ map q,
      (∀ x, (i.hom.app x).base = 𝟙 x.base) ∧
      (∀ x, (i.inv.app x).base = 𝟙 x.base) := by
  let i := (mapCompIso (fst p q) p).symm ≪≫
    coGrothendieckMapIso (TauCeti.Stack.twoFiberProduct.iso p q) ≪≫
    mapCompIso (snd p q) q
  have h (x) : (i.hom.app x).base = 𝟙 x.base := by
    simp only [i, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, coGrothendieckMapIso_hom_app]
    change 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
    simp
  refine ⟨i, h, fun x => ?_⟩
  have e := congrArg (fun f => f.base) (i.hom_inv_id_app x)
  change (i.hom.app x).base ≫ (i.inv.app x).base = 𝟙 x.base at e
  rw [h x] at e
  exact (Category.id_comp (i.inv.app x).base).symm.trans e

end HodgeAtoms.Stack
