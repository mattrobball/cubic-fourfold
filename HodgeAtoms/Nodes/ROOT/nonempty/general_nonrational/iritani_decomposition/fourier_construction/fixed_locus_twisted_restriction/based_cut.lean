module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated

variable {Q : StackInGroupoids.{0}} {I : Type*}
    (s : I → ∀ X : D[Q], X ⟶ X) (L : I → D[Q])
    {X U B₁ B₂ G P G₁ P₁ G₂ P₂ : D[Q]}
    (p : X ⟶ G) (t : G ⟶ P) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (p₁ : X ⟶ G₁) (t₁ : G₁ ⟶ P₁) (l₁ : G₁ ⟶ G₁) (ψ₁ : complexDual B₁ ⟶ G₁)
    (t₂ : G₂ ⟶ P₂) (l₂ : G₂ ⟶ G₂) (ψ₂ : complexDual B₂ ⟶ G₂)
    (m₂ : P₂ ⟶ X⟦(1 : ℤ)⟧) (a : U ⟶ B₁) (b : U ⟶ B₂)

/-- The data of one cut in the derived category of a fixed test stack.
The same comparisons control the domain chain, the two obstruction
arrows, and the incoming absolute map. The final triangle is needed
only for the comparison over the proper source. -/
def bigJFixed_based_cut : Prop :=
  ∃ (G' P' R V : D[Q]) (e : G ≅ G') (f : P ≅ P')
    (t' : G' ⟶ P') (l' : G' ⟶ G') (k : R ⟶ V) (u : R ⟶ R)
    (c : G' ⟶ R) (r : P' ⟶ V) (j : P₁ ⊞ P₂ ≅ V) (c₁ : G₁ ⟶ R) (c₂ : G₂ ⟶ R),
    t ≫ f.hom = e.hom ≫ t' ∧ l ≫ e.hom = e.hom ≫ l' ∧
    bigJFixed_domain_transition s L t' l' k u c r ∧
    biprod.map t₁ t₂ ≫ j.hom = biprod.desc c₁ c₂ ≫ k ∧
    l₁ ≫ c₁ = c₁ ≫ u ∧ l₂ ≫ c₂ = c₂ ≫ u ∧
    complexDualMap a ≫ (ψ ≫ e.hom) ≫ c = ψ₁ ≫ c₁ ∧
    complexDualMap b ≫ (ψ ≫ e.hom) ≫ c = ψ₂ ≫ c₂ ∧
    (p ≫ e.hom) ≫ c = p₁ ≫ c₁ ∧
    ((∀ d : P₁ ⟶ P₁, ∃ z : ℤ, IsIso (𝟙 P₁ + z • d) ∧ IsIso (𝟙 P₁ + (1-z) • d)) →
      ∃ v : R ⟶ P₂, Triangle.mk c₁ v (m₂ ≫ p₁⟦(1 : ℤ)⟧') ∈ distTriang D[Q])

end HodgeAtoms.Stack
