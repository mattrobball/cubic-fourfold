module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_squares
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
/-- The fixing equation for the forward loop is equivalent in the
reverse direction to the equation needed to glue the action. -/
theorem bigJFixed_marked_gluing_cell {M Q T B D : StackInGroupoids.{0}}
    (g : St M ⟶ St B) (p : St Q ⟶ St D)
    (τ : St Q ⟶ St M) (γ : St D ⟶ St B) (c : τ ≫ g ≅ p ≫ γ) (η : p ≅ p)
    {a b : St T ⟶ St M}
    (j : St Q ⟶ St T) (ep : j ≫ b ≅ τ) (ea : j ≫ a ≅ τ) (u : b ≫ g ≅ a ≫ g)
    (hη : ∀ V y, F(g,V).map (cellAt ep.hom V y) ≫ cellAt c.hom V y ≫
      F(γ,V).map (cellAt η.hom V y) = cellAt u.hom V (F(j,V).obj y) ≫
      F(g,V).map (cellAt ea.hom V y) ≫ cellAt c.hom V y) :
    ∀ V y, F(g,V).map (cellAt ea.hom V y) ≫ cellAt c.hom V y ≫
      F(γ,V).map (cellAt η.inv V y) = cellAt u.inv V (F(j,V).obj y) ≫
      F(g,V).map (cellAt ep.hom V y) ≫ cellAt c.hom V y := by
  intro V y
  have hu : cellAt u.inv V (F(j,V).obj y) ≫ cellAt u.hom V (F(j,V).obj y) = 𝟙 _ :=
    congrArg (fun m => cellAt m V (F(j,V).obj y)) u.inv_hom_id
  have he : cellAt η.hom V y ≫ cellAt η.inv V y = 𝟙 _ :=
    congrArg (fun m => cellAt m V y) η.hom_inv_id
  have h := congrArg (fun m => cellAt u.inv V (F(j,V).obj y) ≫ m ≫ F(γ,V).map (cellAt η.inv V y)) (hη V y)
  erw [Category.assoc, Category.assoc, ← Functor.map_comp, he, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.assoc, Category.assoc, ← Category.assoc (cellAt u.inv V _) (cellAt u.hom V _), hu,
    Category.id_comp] at h
  exact h.symm
end HodgeAtoms.Stack
