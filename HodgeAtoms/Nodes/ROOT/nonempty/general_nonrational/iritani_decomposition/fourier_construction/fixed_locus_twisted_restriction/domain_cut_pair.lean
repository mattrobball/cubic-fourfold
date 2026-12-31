module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


/-- When the test domain splits, comparison of the obstruction
arrows before transitivity gives both component equations after it. -/
theorem bigJFixed_domain_cut_pair {Q : StackInGroupoids.{0}}
    {A A₁ A₂ G G₁ G₂ P P₁ P₂ R V : D[Q]}
    {ψ : complexDual A ⟶ G} {ψ₁ : complexDual A₁ ⟶ G₁} {ψ₂ : complexDual A₂ ⟶ G₂}
    {t : G ⟶ P} {t₁ : G₁ ⟶ P₁} {t₂ : G₂ ⟶ P₂} {k : R ⟶ V}
    {c : G ⟶ R} {c₁ : G₁ ⟶ R} {c₂ : G₂ ⟶ R}
    {r : P ⟶ V} {j : P₁ ⊞ P₂ ≅ V} {a : A ⟶ A₁} {b : A ⟶ A₂}
    (hr : t ≫ r = c ≫ k)
    (hj : biprod.map t₁ t₂ ≫ j.hom = biprod.desc c₁ c₂ ≫ k)
    (ha : complexDualMap a ≫ ψ ≫ c = ψ₁ ≫ c₁)
    (hb : complexDualMap b ≫ ψ ≫ c = ψ₂ ≫ c₂) :
    complexDualMap a ≫ (ψ ≫ t) ≫ r = (ψ₁ ≫ t₁) ≫ biprod.inl ≫ j.hom ∧
    complexDualMap b ≫ (ψ ≫ t) ≫ r = (ψ₂ ≫ t₂) ≫ biprod.inr ≫ j.hom := by
  have hl := biprod.inl ≫= hj
  have hm := biprod.inr ≫= hj
  rw [biprod.inl_map_assoc, biprod.inl_desc_assoc] at hl
  rw [biprod.inr_map_assoc, biprod.inr_desc_assoc] at hm
  constructor
  · rw [Category.assoc, hr, reassoc_of% ha, Category.assoc, hl]
  · rw [Category.assoc, hr, reassoc_of% hb, Category.assoc, hm]

end HodgeAtoms.Stack
