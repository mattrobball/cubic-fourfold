module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional

@[expose] public noncomputable section

open CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

universe u

/-- The `k`-multilinear external cup product `(γ_1, …, γ_n) ↦ f_1^* γ_1 ∪ ⋯ ∪ f_n^* γ_n`
on total singular cohomology with coefficients in `k`, taking the cup factors in order
`0, 1, …, n - 1` (and returning `1 ∈ H^0(Z; k)` when `n = 0`). -/
@[blueprint "external_cup_product"]
def externalCupProduct (k : Type u) [CommRing k] {X Z : TopCat.{u}} :
    ∀ (n : ℕ), (Fin n → (Z ⟶ X)) →
      _root_.MultilinearMap (RingHom.id k)
        (fun _ : Fin n =>
          ⨁ r : ℕ, ↥(X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
        (⨁ r : ℕ, ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))
  | n, f =>
    letI : DirectSum.GSemiring (fun r : ℕ =>
        ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)) :=
      singularCohomologyGSemiring Z k
    letI : DirectSum.GAlgebra k (fun r : ℕ =>
        ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r)) :=
      singularCohomologyGAlgebra Z k
    (MultilinearMap.mkPiAlgebraFin k n
      (⨁ r : ℕ, ↥(Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) r))).compLinearMap
      (fun i => (ordinaryCohomologyPullback k (f i).hom).toLinearMap)

end HodgeAtoms
