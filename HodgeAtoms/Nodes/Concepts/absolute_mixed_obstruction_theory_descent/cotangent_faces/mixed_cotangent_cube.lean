module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.mixed_cotangent_triangle
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- A cotangent cube in the inverse orientation of the marked pullback isomorphism. -/
theorem mixedCotangentCube
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ : St M₂ ⟶ St M₁) (i : St B₂ ⟶ St B₁) (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁)
    (c : τ ≫ p₁ ≅ p₂ ≫ i) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂) :
    (dmStackDerivedPullback π₂ hM₂ hU₂).map
          (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P₁ P₂).val ≫
        (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val =
      (((dmDerivedPullbackSquareOfTwoCell π₁ θ τ π₂ cell hM₁ hU₁ hM₂ hU₂).app
          (P₁.cotangentObject hM₁ hB₁)).inv ≫
        (dmStackDerivedPullback θ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val) ≫
        (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val := by
  have e := relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
    p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ hpt P₁ P₂ R₁ R₂
  simpa only [dmDerivedPullbackSquareOfTwoCell, Iso.app_inv, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Category.assoc] using e

/-- Parallel cubes over a fibrewise thin base transport a linearization triangle. -/
theorem mixedCotangentCubePair
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ : St M₂ ⟶ St M₁) (i : St B₂ ⟶ St B₁) (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁)
    (c : τ ≫ p₁ ≅ p₂ ≫ i) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (τ₂ : St M₂ ⟶ St M₁) (i₂ : St B₂ ⟶ St B₁) (iC₂ : St C₂ ⟶ St C₁) (θ₂ : St U₂ ⟶ St U₁)
    (c₂ : τ₂ ≫ p₁ ≅ p₂ ≫ i₂) (eC₂ : iC₂ ≫ q₁ ≅ q₂ ≫ i₂)
    (cell₂ : θ₂ ≫ π₁ ≅ π₂ ≫ τ₂) (eρ₂ : θ₂ ≫ ρ₁ ≅ ρ₂ ≫ iC₂)
    (thin : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) {a b : (St B₁).obj W} (f g : a ⟶ b), f = g)
    (A : RelativeDmCotangentPresentation p₁) (B : RelativeDmCotangentPresentation p₂)
    (C : RelativeDmCotangentPresentation ρ₁) (Q : RelativeDmCotangentPresentation ρ₂)
    (m m₀ : (dmStackDerivedPullback τ hM₁ hM₂).obj (A.cotangentObject hM₁ hB₁) ≅
      (dmStackDerivedPullback τ₂ hM₁ hM₂).obj (A.cotangentObject hM₁ hB₁))
    (hm : m.hom ≫ (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ₂ i₂ c₂ A B).val =
      (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c A B).val)
    (he : m₀ = m) :
    let L := A.cotangentObject hM₁ hB₁
    let ca := dmDerivedPullbackSquareOfTwoCell π₁ θ τ π₂ cell hM₁ hU₁ hM₂ hU₂
    let cb := dmDerivedPullbackSquareOfTwoCell π₁ θ₂ τ₂ π₂ cell₂ hM₁ hU₁ hM₂ hU₂
    let z := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ A C).val
    (dmStackDerivedPullback θ hU₁ hU₂).map z ≫
        (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ C Q).val =
      (ca.app L ≪≫ (dmStackDerivedPullback π₂ hM₂ hU₂).mapIso m₀ ≪≫ (cb.app L).symm).hom ≫
        (dmStackDerivedPullback θ₂ hU₁ hU₂).map z ≫
        (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₂ iC₂ eρ₂ C Q).val := by
  intro L ca cb z
  exact mixedCotangentTriangle (dmStackDerivedPullback π₂ hM₂ hU₂)
    m _ _ hm m₀ he (ca.app L) (cb.app L)
    (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ B Q).val
    ((dmStackDerivedPullback θ hU₁ hU₂).map z)
    ((dmStackDerivedPullback θ₂ hU₁ hU₂).map z)
    (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ C Q).val
    (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₂ iC₂ eρ₂ C Q).val
    (mixedCotangentCube hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
      p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ
      (fun W _ => by apply thin W) A B C Q)
    (mixedCotangentCube hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
      p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ₂ i₂ iC₂ θ₂ c₂ eC₂ cell₂ eρ₂
      (fun W _ => by apply thin W) A B C Q)

end HodgeAtoms
