module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_transition

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


open CategoryTheory.Pretriangulated

variable {Q : StackInGroupoids.{0}} {I : Type*} (s : I → ∀ X : D[Q], X ⟶ X)
    (L : I → D[Q]) {G P R V : D[Q]}
    (t : G ⟶ P) (l : G ⟶ G) (k : R ⟶ V) (u : R ⟶ R)
    (c : G ⟶ R) (r : P ⟶ V)

/-- Expose the smoothing triangles, transitivity square and extension of the chain for each character. -/
theorem bigJFixed_domain_transition_iff :
    bigJFixed_domain_transition s L t l k u c r ↔
    (∃ (K : D[Q]) (a : K ⟶ G) (b : R ⟶ K⟦(1 : ℤ)⟧) (δ : V ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk a c b ∈ distTriang D[Q] ∧ Triangle.mk (a ≫ t) r δ ∈ distTriang D[Q] ∧
      (∀ X : D[Q], X.IsGE (-1) → ∀ f : K⟦(1 : ℤ)⟧ ⟶ X, f = 0)) ∧
    t ≫ r = c ≫ k ∧
    ∀ {n : ℕ} (Pi Gi : Fin (n+2) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i),
      (Pi (Fin.last (n+1))).IsGE (-1) →
      ∀ {P₁ G₁ : D[Q]} (j : P₁ ⊞ Pi (Fin.last (n+1)) ≅ V)
        {t₁ : G₁ ⟶ P₁} {c₁ : G₁ ⟶ R} {c₂ : Gi (Fin.last (n+1)) ⟶ R} {l₁ : G₁ ⟶ G₁},
        biprod.map t₁ (τ (Fin.last (n+1))) ≫ j.hom = biprod.desc c₁ c₂ ≫ k →
        l₁ ≫ c₁ = c₁ ≫ u → li (Fin.last (n+1)) ≫ c₂ = c₂ ≫ u →
        ∀ (ι : I) {Ls : List D[Q]} {d : P₁ ⟶ ⨁ fun i : Fin (n+1) => Pi i.castSucc},
        BigJFixedDomainChain (fun X : D[Q] => X.IsGE (-1)) (s ι) t₁ l₁ Ls d
          (BigJFixedCombTracked (fun i : Fin (n+1) =>
            τ i.castSucc ≫ biproduct.ι (fun k : Fin (n+1) => Pi k.castSucc) i)
            (fun i => li i.castSucc)) →
        ∃ Ξ : (⨁ fun i : Fin (n+1) => Pi i.castSucc) ⊞ Pi (Fin.last (n+1)) ≅ ⨁ Pi,
          (∀ i : Fin (n+1), biproduct.ι (fun k : Fin (n+1) => Pi k.castSucc) i ≫
            biprod.inl ≫ Ξ.hom = biproduct.ι Pi i.castSucc) ∧
          biprod.inr ≫ Ξ.hom = biproduct.ι Pi (Fin.last (n+1)) ∧
          BigJFixedDomainChain (fun X : D[Q] => X.IsGE (-1)) (s ι) t l (L ι :: Ls)
            ((r ≫ j.inv ≫ biprod.map d (𝟙 _)) ≫ Ξ.hom)
            (BigJFixedCombTracked (fun i => τ i ≫ biproduct.ι Pi i) li) := Iff.rfl

end HodgeAtoms.Stack
