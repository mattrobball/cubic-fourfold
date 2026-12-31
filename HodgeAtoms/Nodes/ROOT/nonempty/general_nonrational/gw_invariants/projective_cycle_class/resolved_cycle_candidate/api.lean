module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- The resolved cycle candidate of a finite family is the coefficient-weighted sum of the
resolved cycle candidates of its one-member subfamilies, each taken with coefficient `1`. -/
theorem resolvedCycleCandidate_eq_sum_single
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsProjective X.hom]
    (k m : ℕ)
    (V : Fin m → Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (i : ∀ j, V j ⟶ X)
    (hVIntegral : ∀ j, AlgebraicGeometry.IsIntegral (V j).left)
    (hVClosed : ∀ j, AlgebraicGeometry.IsClosedImmersion (i j).left)
    (hVDimension : ∀ j, topologicalKrullDim (V j).left = (k : WithBot ℕ∞))
    (Y : Fin m → Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (r : ∀ j, Y j ⟶ V j)
    (hRProjective : ∀ j, AlgebraicGeometry.IsProjective (r j).left)
    (hRBirational : ∀ j,
      AlgebraicGeometry.Scheme.BirationalOver (r j).left (𝟙 (V j).left))
    (hYIntegral : ∀ j, AlgebraicGeometry.IsIntegral (Y j).left)
    (hYSmooth : ∀ j, AlgebraicGeometry.SmoothOfRelativeDimension k (Y j).hom)
    (hYProjective : ∀ j, AlgebraicGeometry.IsProjective (Y j).hom)
    (a : Fin m → ℚ) :
    resolvedCycleCandidate X k m V i hVIntegral hVClosed hVDimension Y r hRProjective
        hRBirational hYIntegral hYSmooth hYProjective a =
      ∑ j : Fin m, a j • resolvedCycleCandidate X k 1 (fun _ => V j) (fun _ => i j)
        (fun _ => hVIntegral j) (fun _ => hVClosed j) (fun _ => hVDimension j)
        (fun _ => Y j) (fun _ => r j) (fun _ => hRProjective j) (fun _ => hRBirational j)
        (fun _ => hYIntegral j) (fun _ => hYSmooth j) (fun _ => hYProjective j)
        (fun _ => 1) := by
  simp only [resolvedCycleCandidate, Fin.sum_univ_one, one_smul]

/-- A resolved one-component cycle of coefficient one is the pushforward of the
resolution's rational fundamental class. -/
theorem resolvedCycleCandidate_single
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsProjective X.hom]
    (k : ℕ) (V : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) (i : V ⟶ X)
    (hVIntegral : AlgebraicGeometry.IsIntegral V.left)
    (hVClosed : AlgebraicGeometry.IsClosedImmersion i.left)
    (hVDimension : topologicalKrullDim V.left = (k : WithBot ℕ∞))
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) (r : Y ⟶ V)
    (hRProjective : AlgebraicGeometry.IsProjective r.left)
    (hRBirational : AlgebraicGeometry.Scheme.BirationalOver r.left (𝟙 V.left))
    [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.SmoothOfRelativeDimension k Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] :
    resolvedCycleCandidate X k 1 (fun _ => V) (fun _ => i) (fun _ => hVIntegral)
      (fun _ => hVClosed) (fun _ => hVDimension) (fun _ => Y) (fun _ => r)
      (fun _ => hRProjective) (fun _ => hRBirational) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => 1) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k)
        (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap (r ≫ i))) (rationalFundamentalClass k Y) := by
  simp only [resolvedCycleCandidate, Fin.sum_univ_one, one_smul,
    rationalFundamentalClass_eq_analytic_orientation]

end HodgeAtoms

end
