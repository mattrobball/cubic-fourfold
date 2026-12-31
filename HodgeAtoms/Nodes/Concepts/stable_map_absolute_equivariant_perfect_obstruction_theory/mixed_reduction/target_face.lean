module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell

import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cotangent_faces.mixed_cotangent_cube
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- A factored universal differential on a curve pulls back through the
specified comparison of target cotangents. The formula retains the original
identification of its source and the square cell for the target map. -/
theorem markedTargetDifferentialFace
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

    (thin : ∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) {a b : (St B₁).obj W} (f g : a ⟶ b), f = g)
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂) :
    let J := dmStackDerivedPullback θ hU₁ hU₂
    let L := dmStackDerivedPullback π₂ hM₂ hU₂
    let m := (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P₁ P₂).val
    let cmp := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val
    let d₁ := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val
    let d₂ := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val
    let sq := (dmDerivedPullbackSquareOfTwoCell π₁ θ τ π₂ cell hM₁ hU₁ hM₂ hU₂).app
      (P₁.cotangentObject hM₁ hB₁)
    ∀ {A : DerivedCategory (DifferentialStackModules U₁)}
      (a : A ≅ (dmStackDerivedPullback π₁ hM₁ hU₁).obj (P₁.cotangentObject hM₁ hB₁))
      (d : A ⟶ R₁.cotangentObject hU₁ hC₁),
      a.hom ≫ d₁ = d →
      (J.map a.hom ≫ sq.hom ≫ L.map m) ≫ d₂ = J.map d ≫ cmp := by
  intro J L m cmp d₁ d₂ sq A a d hd
  have h : L.map m ≫ d₂ = (sq.inv ≫ J.map d₁) ≫ cmp :=
    mixedCotangentCube hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
      p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ
      (fun W _ => by apply thin W) P₁ P₂ R₁ R₂
  rw [← hd, J.map_comp, Category.assoc, Category.assoc, h, Category.assoc sq.inv,
    Iso.hom_inv_id_assoc, Category.assoc]

end HodgeAtoms
