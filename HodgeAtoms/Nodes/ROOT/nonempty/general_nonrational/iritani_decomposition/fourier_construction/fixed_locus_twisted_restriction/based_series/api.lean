module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)



variable {Q : StackInGroupoids.{0}} {n : ℕ} {I : Type*} {X U : D[Q]}
    (src : Prop) (B : Fin (n+1) → D[Q]) (C : BigJFixedBasedPiece X (B 0))
    (R : ∀ j : Fin n, BigJFixedBasedPiece X (B j.succ)) (F : BigJFixedBasedPiece X U)
    (s : I → ∀ X : D[Q], X ⟶ X) (L : Fin n → I → D[Q]) (res : ∀ i, U ⟶ B i)

/-- Use an arbitrary indexing of the prescribed centre and arms. -/
theorem bigJFixed_based_series_iff :
    bigJFixed_based_series src B C R F s L res ↔
    ∀ D : ∀ i, BigJFixedBasedPiece X (B i), D 0 = C → (∀ j : Fin n, D j.succ = R j) →
      bigJFixed_based_chain src B (fun i => (D i).P) (fun i => (D i).G)
        (fun i => (D i).t) (fun i => (D i).l) (fun i => (D i).ψ)
        (fun i => (D i).p) (fun i => (D i).m) F.p F.t F.l F.ψ s L res := Iff.rfl

end HodgeAtoms.Stack
