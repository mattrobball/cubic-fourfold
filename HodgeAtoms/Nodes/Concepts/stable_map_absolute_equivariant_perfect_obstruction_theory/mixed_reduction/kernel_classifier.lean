module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Compare the two pullbacks of a classifier via a family on the base.
The comparison transports the specified family identification along the
kernel pair arrow, and is the identity on the diagonal. -/
theorem kernelClassifierTransport {P Z M B G : SchPseudofunctor.{0}}
    (q : P ⟶ Z) (r : Z ⟶ G) (p : P ⟶ M) (g : M ⟶ B) (d : B ⟶ G)
    (w : q ≫ r ≅ p ≫ g ≫ d) :
    let a := TauCeti.Stack.twoFiberProduct.fst q q
    let b := TauCeti.Stack.twoFiberProduct.snd q q
    ∃ β : ((a ≫ p) ≫ g) ≫ d ≅ ((b ≫ p) ≫ g) ≫ d,
      (∀ V (x : (TauCeti.Stack.twoFiberProduct q q).obj V),
        cellAt β.hom V x = cellAt w.inv V x.fst ≫
          (r.app V).toFunctor.map x.iso.hom ≫ cellAt w.hom V x.snd) ∧
      ∀ V (x : P.obj V), cellAt β.hom V ⟨x, x, Iso.refl _⟩ = 𝟙 _ := by
  intro a b
  let c := twoFibreProductComm q q
  let β := α_ (a ≫ p) g d ≪≫ α_ a p (g ≫ d) ≪≫ whiskerLeftIso a w.symm ≪≫
    (α_ a q r).symm ≪≫ whiskerRightIso c r ≪≫ α_ b q r ≪≫ whiskerLeftIso b w ≪≫
    (α_ b p (g ≫ d)).symm ≪≫ (α_ (b ≫ p) g d).symm
  have h (V) (x : (TauCeti.Stack.twoFiberProduct q q).obj V) :
      cellAt β.hom V x = cellAt w.inv V x.fst ≫
        (r.app V).toFunctor.map x.iso.hom ≫ cellAt w.hom V x.snd := by
    change 𝟙 _ ≫ 𝟙 _ ≫ cellAt w.inv V x.fst ≫ 𝟙 _ ≫
      (r.app V).toFunctor.map x.iso.hom ≫ 𝟙 _ ≫ cellAt w.hom V x.snd ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
    erw [Category.comp_id (cellAt w.hom V x.snd)]
  refine ⟨β, h, fun V x => ?_⟩
  refine (h V ⟨x, x, Iso.refl _⟩).trans ?_
  change cellAt w.inv V x ≫ (r.app V).toFunctor.map (𝟙 _) ≫ cellAt w.hom V x = _
  erw [CategoryTheory.Functor.map_id, Category.id_comp (cellAt w.hom V x)]
  exact congrArg (fun m => cellAt m V x) w.inv_hom_id

end HodgeAtoms.Stack
