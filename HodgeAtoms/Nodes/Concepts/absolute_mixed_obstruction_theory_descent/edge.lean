module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Bicategory

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Naturality of the quotient action cell transports a comparison on a
single overlap to a comparison between the corresponding triangle edges. -/
theorem actionEdgeTransport {D R P H X Q T : SchPseudofunctor.{u}}
    (a b : R ⟶ P) (p : P ⟶ X) (w : R ⟶ H) (pr m : H ⟶ X)
    (A : X ⟶ Q) (c : m ≫ A ≅ pr ≫ A)
    (s : a ≫ p ≅ w ≫ pr) (t : b ≫ p ≅ w ≫ m)
    (l : D ⟶ R) (τ : D ⟶ T) (f : T ⟶ H) (e : l ≫ w ≅ τ ≫ f) :
    let src := α_ l a p ≪≫ whiskerLeftIso l s ≪≫ (α_ l w pr).symm ≪≫
      whiskerRightIso e pr ≪≫ α_ τ f pr
    let tgt := α_ l b p ≪≫ whiskerLeftIso l t ≪≫ (α_ l w m).symm ≪≫
      whiskerRightIso e m ≪≫ α_ τ f m
    ∀ V x, (A.app V).toFunctor.map (cellAt tgt.hom V x) ≫
        cellAt c.hom V (((τ ≫ f).app V).toFunctor.obj x) =
      (A.app V).toFunctor.map (cellAt t.hom V ((l.app V).toFunctor.obj x)) ≫
        cellAt c.hom V (((l ≫ w).app V).toFunctor.obj x) ≫
        (A.app V).toFunctor.map (cellAt s.inv V ((l.app V).toFunctor.obj x)) ≫
        (A.app V).toFunctor.map (cellAt src.hom V x) := by
  intro src tgt V x
  let y := (l.app V).toFunctor.obj x
  let d := cellAt e.hom V x
  have hs : cellAt src.hom V x = cellAt s.hom V y ≫ (pr.app V).toFunctor.map d := by
    change 𝟙 _ ≫ cellAt s.hom V y ≫ 𝟙 _ ≫ (pr.app V).toFunctor.map d ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have ht : cellAt tgt.hom V x = cellAt t.hom V y ≫ (m.app V).toFunctor.map d := by
    change 𝟙 _ ≫ cellAt t.hom V y ≫ 𝟙 _ ≫ (m.app V).toFunctor.map d ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have h : cellAt s.inv V y ≫ cellAt s.hom V y = 𝟙 _ :=
    congrArg (fun r => cellAt r V y) s.inv_hom_id
  have hn : (A.app V).toFunctor.map ((m.app V).toFunctor.map d) ≫
      cellAt c.hom V (((τ ≫ f).app V).toFunctor.obj x) =
      cellAt c.hom V (((l ≫ w).app V).toFunctor.obj x) ≫
        (A.app V).toFunctor.map ((pr.app V).toFunctor.map d) :=
    (c.hom.as.app V).toNatTrans.naturality d
  rw [hs, ht, Functor.map_comp, Category.assoc, hn, ← Functor.map_comp,
    ← Category.assoc (cellAt s.inv V y), h, Category.id_comp]

end HodgeAtoms.Stack
