module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class

@[expose] public section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial

noncomputable section

namespace HodgeAtoms

/-- For a finite presentation of a rational `k`-cycle on a complex projective variety, take the
complex-oriented fundamental class of each chosen smooth projective resolution, change integral
singular-homology coefficients to rational coefficients, push forward along the composite to the
ambient variety, and form the indicated finite rational linear combination. The resolution
conditions are inputs: this definition does not assert their existence, independence, or descent
under rational equivalence. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate"]
noncomputable def resolvedCycleCandidate
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (k m : ℕ)
    (V : Fin m → Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (i : ∀ j, V j ⟶ X)
    (_hVIntegral : ∀ j, AlgebraicGeometry.IsIntegral (V j).left)
    (_hVClosed : ∀ j, AlgebraicGeometry.IsClosedImmersion (i j).left)
    (_hVDimension : ∀ j, topologicalKrullDim (V j).left = (k : WithBot ℕ∞))
    (Y : Fin m → Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (r : ∀ j, Y j ⟶ V j)
    (_hRProjective : ∀ j, AlgebraicGeometry.IsProjective (r j).left)
    (_hRBirational : ∀ j,
      AlgebraicGeometry.Scheme.BirationalOver (r j).left (𝟙 (V j).left))
    (hYIntegral : ∀ j, AlgebraicGeometry.IsIntegral (Y j).left)
    (hYSmooth : ∀ j, AlgebraicGeometry.SmoothOfRelativeDimension k (Y j).hom)
    (hYProjective : ∀ j, AlgebraicGeometry.IsProjective (Y j).hom)
    (a : Fin m → ℚ) :
    AlgebraicTopology.Singular.Homology ℚ (TopCat.of (AlgebraicGeometry.ComplexPoint X)) (2 * k) := by
  exact ∑ j : Fin m, a j • by
    letI : AlgebraicGeometry.IsIntegral (Y j).left := hYIntegral j
    letI : AlgebraicGeometry.SmoothOfRelativeDimension k (Y j).hom := hYSmooth j
    letI : AlgebraicGeometry.IsProjective (Y j).hom := hYProjective j
    let sourceSpace : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint (Y j))
    let targetSpace : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint X)
    let integralFundamentalClass :
        AlgebraicTopology.Singular.Homology ℤ sourceSpace (2 * k) :=
      Classical.choose (ExistsUnique.exists
        (HodgeAtoms.analytic_manifold_orientation_fundamental_class k (Y j)).2.2.2)
    let rationalFundamentalClass :
      AlgebraicTopology.Singular.Homology ℚ sourceSpace (2 * k) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        sourceSpace (2 * k) integralFundamentalClass
    exact AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
      (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r j ≫ i j)))
      rationalFundamentalClass

end HodgeAtoms

end
