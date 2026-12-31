module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell
public section
open CategoryTheory
open scoped Bicategory
namespace HodgeAtoms.Stack

/-- The inverse cell intertwines the transported chart and its original. -/
theorem markedChartCellReverse {𝓑 : Type*} [Bicategory 𝓑] {u z w x b p : 𝓑}
    (g : z ⟶ x) (h : w ⟶ x) (e : z ⟶ w) (a : g ≅ e ≫ h)
    (f : x ⟶ b) (l : u ⟶ z) (i : u ⟶ p) (k : p ⟶ b)
    (d : i ≫ k ≅ l ≫ g ≫ f) :
    let r := Bicategory.whiskerRightIso a f ≪≫ (α_ e h f)
    let s := Bicategory.whiskerLeftIso l a ≪≫ (α_ l e h).symm
    let t := d ≪≫ Bicategory.whiskerLeftIso l r ≪≫ (α_ l e (h ≫ f)).symm
    Bicategory.whiskerRightIso s.symm f ≪≫ ((α_ l g f) ≪≫ d.symm) =
      (α_ (l ≫ e) h f) ≪≫ t.symm := by
  intro r s t
  have h₁ := markedChartCell g h e a f l i k d
  exact (congrArg (fun j => (Bicategory.whiskerRightIso s f).symm ≪≫ j) h₁.symm).trans
    (Iso.ext ((Bicategory.whiskerRightIso s f).inv_hom_id_assoc ((α_ (l ≫ e) h f) ≪≫ t.symm).hom))

end HodgeAtoms.Stack
