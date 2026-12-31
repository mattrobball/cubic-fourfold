module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
public import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- The scalar extension of the total rational singular-cohomology pullback along a morphism,
transported across the total Betti-to-de Rham comparisons, is a map between the total
holomorphic de Rham hypercohomologies. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.center_pullback_hodge_morphism.child1"]
theorem centerPullbackDeRhamTransport
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] :
    ∃ G : (⨁ k : ℕ, DeRhamHypercohomology Y (k : ℤ)) →ₗ[ℂ]
        (⨁ k : ℕ, DeRhamHypercohomology X (k : ℤ)),
      ∀ z : ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type)),
        totalBettiToDeRham X
            (((DirectSum.lmap (fun k : ℕ =>
              cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ) z) =
          G (totalBettiToDeRham Y z) := by
  let eY := LinearEquiv.ofBijective (totalBettiToDeRham Y) (totalBettiToDeRham_bijective Y)
  let eX := LinearEquiv.ofBijective (totalBettiToDeRham X) (totalBettiToDeRham_bijective X)
  let F : (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))) →ₗ[ℂ]
      (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) :=
    (DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap f)))).baseChange ℂ
  refine ⟨(eX.toLinearMap).comp (F.comp eY.symm.toLinearMap), fun z => ?_⟩
  have h1 : eY z = totalBettiToDeRham Y z := rfl
  have h2 : eX (F z) = totalBettiToDeRham X (F z) := rfl
  have h3 : (eX.toLinearMap.comp (F.comp eY.symm.toLinearMap)) (eY z) = eX (F z) := by
    simp [LinearEquiv.symm_apply_apply]
  rw [← h2, ← h3, h1]

end HodgeAtoms
