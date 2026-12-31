module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a compact Hausdorff second-countable complex manifold `M` of complex dimension `d`, the
integral singular first Chern class `integralFirstChernClass d M L` of a holomorphic line bundle
`L`, transported to Tau Ceti's singular cohomology model via `cochainModelComparison`, equals
the geometric Euler class of `L` with model fibre `ℂ`.

This depends on the raw statement `complexLineBundleC1_eq_neg_tauCetiEuler`; compose it with
the symmetric form of `geometricLineEulerClass_eq_neg_tauCetiEuler`. -/
@[blueprint "complex_line_bundle_c1_eq_geometric_euler"]
theorem complexLineBundleC1_eq_geometricEuler
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let X := TopCat.of M
    (cochainModelComparison ℤ X 2).hom (integralFirstChernClass d M L) =
      geometricLineEulerClass M ℂ L (Module.finrank_self ℂ) :=
  (complexLineBundleC1_eq_neg_tauCetiEuler d M L).trans
    (geometricLineEulerClass_eq_neg_tauCetiEuler M L).symm

end HodgeAtoms
