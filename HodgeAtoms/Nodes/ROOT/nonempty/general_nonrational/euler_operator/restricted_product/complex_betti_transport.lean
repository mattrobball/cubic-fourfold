module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiCompare
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms


/-- `complexBettiCompare` is the map induced on cohomology by the cochain isomorphism chosen in
`betti_hc_cochain_comparison`. -/
theorem complexBettiCompare_eq_choose (T : TopCat.{0}) (r : ℕ) :
    complexBettiCompare T r =
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv := by
  have hc : Classical.choose (betti_hc_cochain_comparison ℂ) T = bettiHcCochainIso ℂ T := by
    apply Iso.ext
    ext j φ
    exact (Classical.choose_spec (betti_hc_cochain_comparison ℂ)).1 T j φ
  rw [hc]
  rfl



end HodgeAtoms
