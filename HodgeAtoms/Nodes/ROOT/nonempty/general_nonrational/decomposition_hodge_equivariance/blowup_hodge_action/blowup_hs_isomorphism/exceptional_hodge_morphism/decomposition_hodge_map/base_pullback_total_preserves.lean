module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.base_pullback_integral_target
import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- Total rational pullback preserves the componentwise Hodge pieces. -/
@[blueprint "base_pullback_total_preserves"]
theorem basePullbackTotalPreserves
    (X Xtilde : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom]
    [Smooth Xtilde.hom] [IsProjective Xtilde.hom]
    (φ : Xtilde ⟶ X) :
    ∀ pq : ℤ × ℤ,
      (TwistInvariance.componentwiseBettiHodgePiece X pq).map
        ((DirectSum.lmap (fun k : ℕ =>
          cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap φ)))).baseChange ℂ) ≤
        TwistInvariance.componentwiseBettiHodgePiece Xtilde pq := by
  intro pq
  rintro y ⟨x, hx, rfl⟩
  simp only [TwistInvariance.componentwiseBettiHodgePiece, Submodule.mem_iInf] at hx ⊢
  intro Y i hi ho hI hS hP
  letI : AlgebraicGeometry.IsIntegral Y.left := hI
  letI : Smooth Y.hom := hS
  letI : IsProjective Y.hom := hP
  rw [Submodule.mem_comap]
  have h := basePullbackIntegralTarget X Xtilde Y φ i pq ⟨x, hx, rfl⟩
  simpa only [LinearMap.comp_apply] using h

end HodgeAtoms
