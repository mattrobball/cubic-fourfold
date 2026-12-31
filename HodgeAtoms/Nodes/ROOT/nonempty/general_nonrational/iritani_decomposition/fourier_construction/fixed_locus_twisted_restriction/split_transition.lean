module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition.api

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated


/-- Transport the two smoothing triangles to the specified binary
splitting of the cut domain. The comparison from each component then
lies over the inclusion of its own summand. -/
theorem bigJFixed_split_transition {Q : StackInGroupoids.{0}} {I : Type*}
    {s : I → ∀ X : D[Q], X ⟶ X} {L : I → D[Q]}
    {G G₁ G₂ P P₁ P₂ R V : D[Q]}
    {t : G ⟶ P} {t₁ : G₁ ⟶ P₁} {t₂ : G₂ ⟶ P₂} {k : R ⟶ V}
    {c : G ⟶ R} {c₁ : G₁ ⟶ R} {c₂ : G₂ ⟶ R}
    {l : G ⟶ G} {u : R ⟶ R} {r : P ⟶ V} {j : P₁ ⊞ P₂ ≅ V}
    (step : bigJFixed_domain_transition s L t l k u c r)
    (hj : biprod.map t₁ t₂ ≫ j.hom = biprod.desc c₁ c₂ ≫ k) :
    ∃ (K : D[Q]) (a : K ⟶ G) (b : R ⟶ K⟦(1 : ℤ)⟧) (δ : P₁ ⊞ P₂ ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk a c b ∈ distTriang D[Q] ∧
      Triangle.mk (a ≫ t) (r ≫ j.inv) δ ∈ distTriang D[Q] ∧
      (∀ X : D[Q], X.IsGE (-1) → ∀ f : K⟦(1 : ℤ)⟧ ⟶ X, f = 0) ∧
      t ≫ r ≫ j.inv = c ≫ k ≫ j.inv ∧
      c₁ ≫ k ≫ j.inv = t₁ ≫ biprod.inl ∧
      c₂ ≫ k ≫ j.inv = t₂ ≫ biprod.inr := by
  obtain ⟨⟨K,a,b,δ,ha,hr,orth⟩,ht,_⟩ := (bigJFixed_domain_transition_iff ..).mp step
  refine ⟨K,a,b,j.hom ≫ δ,ha,?_,orth,?_,?_,?_⟩
  · refine isomorphic_distinguished _ hr _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) j ?_ ?_ ?_)
    · simp
    · simp
    · simp
  · rw [reassoc_of% ht]
  · have hl := biprod.inl ≫= hj
    rw [biprod.inl_map_assoc, biprod.inl_desc_assoc] at hl
    rw [← Category.assoc, ← hl, Category.assoc, Category.assoc, j.hom_inv_id,
      Category.comp_id]
  · have hr' := biprod.inr ≫= hj
    rw [biprod.inr_map_assoc, biprod.inr_desc_assoc] at hr'
    rw [← Category.assoc, ← hr', Category.assoc, Category.assoc, j.hom_inv_id,
      Category.comp_id]

end HodgeAtoms.Stack
