module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.«def».concept.poincare_dual.cap_bijective

public section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Cap product with the rational image of a chart-normalized integral class on a smooth
connected projective complex fivefold is injective in degree 2. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.cap_injective"]
theorem capQ_injective
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension 5 Y.hom]
    [IsProjective Y.hom] [ConnectedSpace Y.left]
    (cP : Homology ℤ (TopCat.of (ComplexPoint Y)) (2 * 5))
    (hcP : ∀ (x : ComplexPoint Y) (φ : OpenPartialHomeomorph (ComplexPoint Y) (Fin 5 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω (ComplexPoint Y) →
      ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cP =
          chartLocalClass 5 φ x hx) :
    Function.Injective fun κ : Cohomology ℚ (TopCat.of (ComplexPoint Y)) 2 =>
      standardCapCohomologyLinear ℚ (TopCat.of (ComplexPoint Y)) 2 8 κ
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint Y)) (2 + 8) cP) := by
  obtain ⟨hReal, o, ho⟩ := complexChartTauOrientation 5 (ComplexPoint Y)
  letI := hReal
  have hcEq : cP = (TauCeti.uliftIntHomologyIso (TopCat.of (ComplexPoint Y)) (2 * 5)).hom
      (o.fundamentalClass (Module.finrank_fin_fun ℝ)) :=
    (integral_complex_fundamental_class 5 Y).unique hcP ho
  have htoQ : (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y)) (2 + 8) cP =
      coefficientFundamentalClass ℚ (2 + 8) (ComplexPoint Y) o := by
    rw [coefficientFundamentalClass_value]
    exact congrArg _ hcEq
  have hbij := standardCap_coefficientFundamentalClass_bijective ℚ 2 8 (ComplexPoint Y) o
  intro a b hab
  apply hbij.injective
  rw [← htoQ]
  exact hab

end HodgeAtoms
