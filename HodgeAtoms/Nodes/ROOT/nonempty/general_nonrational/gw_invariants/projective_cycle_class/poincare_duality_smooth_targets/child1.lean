module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms.Nodes

/-- The rational cap product with the orientation-normalized fundamental class on
a compact oriented topological manifold. For a homological orientation `o` (Tau Ceti) of the
real `n`-manifold `M`, let `[M]_ℚ = coefficientFundamentalClass ℚ n M o`, the image under
`ℤ → ℚ` on chains of Tau Ceti's integral fundamental class `o.fundamentalClass`; for complementary degrees `p + q = n` this is the `ℚ`-linear
map sending a Tau Ceti singular cohomology class `α` in degree `p` to
`α ∩ [M]_ℚ` in rational singular homology in degree `q`: it is the HodgeConjecture
cap map `HodgeAtoms.capFundamentalClass ℚ n M o p q hpq` (the Alexander--Whitney cap
with `[M]_ℚ`) precomposed with the inverse of the canonical comparison
`HodgeAtoms.cochainModelComparison ℚ (TopCat.of M) p` from HodgeConjecture to
Tau Ceti cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.child1"]
noncomputable def rationalCapWithFundamentalClass
    (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Fin n → ℝ) M] [CompactSpace M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
    (p q : ℕ) (hpq : p + q = n) :
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p).obj
      (Opposite.op (TopCat.of M)) →ₗ[ℚ] Homology ℚ (TopCat.of M) q :=
  (HodgeAtoms.capFundamentalClass ℚ n M o p q hpq).comp
    (HodgeAtoms.cochainModelComparison ℚ (TopCat.of M) p).symm.toLinearEquiv.toLinearMap

end HodgeAtoms.Nodes
