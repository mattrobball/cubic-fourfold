module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coupled

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


variable {Q : StackInGroupoids.{0}} {n : ℕ} {U G P : D[Q]}
    (B Pi Gi : Fin (n+1) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i)
    (li : ∀ i, Gi i ⟶ Gi i) (ψi : ∀ i, complexDual (B i) ⟶ Gi i)
    (t : G ⟶ P) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (s : ∀ X : D[Q], X ⟶ X) (L : List D[Q]) (res : ∀ i, U ⟶ B i)
    (d : P ⟶ ⨁ Pi)

/-- Characterize the coupled comparison by the domain chain and the component equations. -/
theorem bigJFixed_coupled_iff :
    bigJFixed_coupled B Pi Gi τ li ψi t l ψ s L res d ↔
    BigJFixedDomainChain (fun X : D[Q] => X.IsGE (-1)) s t l L d
      (BigJFixedCombTracked (fun i => τ i ≫ biproduct.ι Pi i) li) ∧
    ∀ i, complexDualMap (res i) ≫ (ψ ≫ t) ≫ d = (ψi i ≫ τ i) ≫ biproduct.ι Pi i := Iff.rfl

end HodgeAtoms.Stack
