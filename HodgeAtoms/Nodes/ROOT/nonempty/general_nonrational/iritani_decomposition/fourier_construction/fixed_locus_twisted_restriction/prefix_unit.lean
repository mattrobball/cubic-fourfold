module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- If both child loops become trivial at a section, so does the loop on
the product. This applies also to unstable prestable domains. -/
theorem bigJFixed_prefix_unit {D Q B₁ B₂ S : StackInGroupoids.{0}}
    {a₁ : St D ⟶ St B₁} {a₂ : St D ⟶ St B₂} {b₁ : St B₁ ⟶ St S} {b₂ : St B₂ ⟶ St S}
    (cart : IsTwoCartesian a₁ a₂ b₁ b₂)
    {q : St Q ⟶ St D} {x₁ : St Q ⟶ St B₁} {x₂ : St Q ⟶ St B₂}
    (e₁ : x₁ ≅ q ≫ a₁) (e₂ : x₂ ≅ q ≫ a₂)
    (η₁ : x₁ ≅ x₁) (η₂ : x₂ ≅ x₂) (η : q ≅ q)
    (h₁ : e₁ ≪≫ whiskerRightIso η a₁ = η₁ ≪≫ e₁)
    (h₂ : e₂ ≪≫ whiskerRightIso η a₂ = η₂ ≪≫ e₂)
    {W : SchPseudofunctor.{0}} (w : W ⟶ St Q)
    (hw₁ : whiskerLeftIso w η₁ = Iso.refl _) (hw₂ : whiskerLeftIso w η₂ = Iso.refl _) :
    whiskerLeftIso w η = Iso.refl _ := by
  obtain ⟨c,hc⟩ := exists_twoCartesianCell cart
  have joint := (isTwoCartesianWithCell_iff_points.mp hc).1
  apply Iso.ext
  ext V x
  let y := F(w,V).obj x
  change cellAt η.hom V y = 𝟙 _
  have proj {B : SchPseudofunctor.{0}} (a : St D ⟶ B)
      {f : St Q ⟶ B} (e : f ≅ q ≫ a) (s : f ≅ f)
      (h : e ≪≫ whiskerRightIso η a = s ≪≫ e) (hw : whiskerLeftIso w s = Iso.refl _) :
      F(a,V).map (cellAt η.hom V y) = F(a,V).map (𝟙 (F(q,V).obj y)) := by
    have hi : IsIso (cellAt e.hom V y) :=
      ⟨cellAt e.inv V y,congrArg (fun k => cellAt k V y) e.hom_inv_id,
        congrArg (fun k => cellAt k V y) e.inv_hom_id⟩
    have hy : cellAt s.hom V y = 𝟙 _ := congrArg (fun k => cellAt k.hom V x) hw
    have he : cellAt e.hom V y ≫ F(a,V).map (cellAt η.hom V y) =
        cellAt s.hom V y ≫ cellAt e.hom V y := congrArg (fun k => cellAt k.hom V y) h
    apply (cancel_epi (cellAt e.hom V y)).mp
    erw [he,hy,Category.id_comp,CategoryTheory.Functor.map_id,Category.comp_id]
  exact joint V _ _ _ _ (proj a₁ e₁ η₁ h₁ hw₁) (proj a₂ e₂ η₂ h₂ hw₂)

end HodgeAtoms.Stack
