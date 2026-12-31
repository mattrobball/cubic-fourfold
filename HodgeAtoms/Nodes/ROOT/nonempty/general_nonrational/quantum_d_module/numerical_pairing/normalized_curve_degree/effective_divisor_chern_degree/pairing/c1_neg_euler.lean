module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.integral_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Topology.VectorBundle.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler_oriented_real
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison
import HodgeAtoms.Nodes.«def».thom_class.exists_isOrientedThomClass_euler_eq
import HodgeAtoms.Nodes.def.thom_class.ulift_integral_cohomology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_neg_euler_cancel

public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The signed exponential sequence formula in the integral cohomology model. -/
private theorem complexLineBundleC1_eq_neg_integralEuler
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let X := TopCat.of M
    let o : TauCeti.VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
      (TauCeti.VectorBundleOrientation.complex ℂ L).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
    (cochainModelComparison ℤ X 2).hom (integralFirstChernClass d M L) =
      -(X.integralCohomologyEquiv 2 ((X.uliftIntegralCohomologyIso 2).hom
        (o.eulerClass Complex.finrank_real_complex))) := by
  rename_i instR _ _ _ _ _ _ _
  have : ∀ x, FiniteDimensional ℝ (L x) := fun x => VectorBundle.finiteDimensional ℝ ℂ L x
  obtain rfl : instR = fun x => Module.complexToReal (L x) :=
    funext (complexLineBundleOrientedRealBridge L).1
  obtain ⟨o, ho, hframe⟩ := (complexLineBundleOrientedRealBridge L).2
  have hline : ∀ x, Module.finrank ℂ (L x) = 1 := fun x =>
    (VectorBundle.finrank_eq ℂ ℂ L x).trans (Module.finrank_self ℂ)
  let X := TopCat.of M
  let p : TauCeti.VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
    (TauCeti.VectorBundleOrientation.complex ℂ L).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
  obtain ⟨u, hu, heuler⟩ := exists_isOrientedThomClass_euler_eq
    Complex.finrank_real_complex p o ho
  have hc := exponentialSequenceC1SingularComparison d M L hline o hframe u hu
  refine (congrArg (cochainModelComparison ℤ X 2).hom.hom hc).trans ?_
  refine (cochainModelComparison_neg_cast_inv_euler Complex.finrank_real_complex u).trans ?_
  exact congrArg Neg.neg heuler

/-- On a compact Hausdorff second-countable complex manifold `M` of complex dimension `d`, the
integral singular first Chern class `integralFirstChernClass d M L` of a holomorphic line bundle
`L`, transported to Tau Ceti's singular cohomology model via `cochainModelComparison`, equals the
negative of Tau Ceti's Euler class of `L` equipped with its canonical complex orientation
(transported from coefficients `ULift ℤ` to `ℤ` via `singularCochainULiftIso`). -/
@[blueprint "complex_line_bundle_c1_eq_neg_tau_ceti_euler"]
theorem complexLineBundleC1_eq_neg_tauCetiEuler
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, Module ℝ (L x)] [∀ x, IsScalarTower ℝ ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let X := TopCat.of M
    let o : TauCeti.VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
      (TauCeti.VectorBundleOrientation.complex ℂ L).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
    (cochainModelComparison ℤ X 2).hom (integralFirstChernClass d M L) =
      -((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ X).1).hom
          (o.eulerClass Complex.finrank_real_complex) := by
  let X := TopCat.of M
  let p : TauCeti.VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
    (TauCeti.VectorBundleOrientation.complex ℂ L).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
  exact (complexLineBundleC1_eq_neg_integralEuler d M L).trans
    (congrArg Neg.neg (uliftIntegralCohomologyIso_eq_cochainULiftIso X (1 + 1)
      (p.eulerClass Complex.finrank_real_complex)))

end HodgeAtoms
