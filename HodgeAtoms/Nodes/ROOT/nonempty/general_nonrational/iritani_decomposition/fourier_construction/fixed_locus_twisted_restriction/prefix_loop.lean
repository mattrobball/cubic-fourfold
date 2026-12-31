module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The loops of the two marked pieces lift to a loop of their common
parameter in the product over the ground scheme. -/
theorem bigJFixed_prefix_loop {D Q B₁ B₂ : StackInGroupoids.{0}} {S : Scheme.{0}}
    {a₁ : St D ⟶ St B₁} {a₂ : St D ⟶ St B₂}
    {b₁ : St B₁ ⟶ St (schemeStack S)} {b₂ : St B₂ ⟶ St (schemeStack S)}
    (cart : IsTwoCartesian a₁ a₂ b₁ b₂)
    {q : St Q ⟶ St D} {x₁ : St Q ⟶ St B₁} {x₂ : St Q ⟶ St B₂}
    (e₁ : x₁ ≅ q ≫ a₁) (e₂ : x₂ ≅ q ≫ a₂)
    (η₁ : x₁ ≅ x₁) (η₂ : x₂ ≅ x₂) :
    ∃ η : q ≅ q, e₁ ≪≫ whiskerRightIso η a₁ = η₁ ≪≫ e₁ ∧
      e₂ ≪≫ whiskerRightIso η a₂ = η₂ ≪≫ e₂ := by
  obtain ⟨c,hc⟩ := exists_twoCartesianCell cart
  let L := e₁.symm ≪≫ η₁ ≪≫ e₁
  let R := e₂.symm ≪≫ η₂ ≪≫ e₂
  obtain ⟨η,hη⟩ := exists_two_cell_of_withCell hc (v := q) (v' := q) L.hom R.hom
    (fun _ _ => Discrete.hom_eq)
  have hl : whiskerRightIso η a₁ = L := by
    apply Iso.ext
    ext V x
    exact (hη V x).1
  have hr : whiskerRightIso η a₂ = R := by
    apply Iso.ext
    ext V x
    exact (hη V x).2
  exact ⟨η,by rw [hl]; simp [L],by rw [hr]; simp [R]⟩
end HodgeAtoms.Stack
