module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
public import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms



/-- The total comparison from HodgeConjecture's complex singular cohomology of `T` to
Tau Ceti's: the direct sum of the inverses of `complexBettiCompare`. -/
@[blueprint "HodgeAtoms.complexBettiToTauCeti"]
noncomputable def complexBettiToTauCeti (T : TopCat.{0}) :
    (⨁ n : ℕ, Singular.Cohomology ℂ T n) ≃ₗ[ℂ]
      ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) :=
  DirectSum.congrLinearEquiv (fun r => (complexBettiCompare T r).symm)


end HodgeAtoms
