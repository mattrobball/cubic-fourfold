module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_finite_dimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_conj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_internal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open TauCeti TauCeti.Hodge
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- For a smooth projective complex scheme the componentwise pieces form a finite Hodge
bigrading on the complexification of its finite-dimensional total rational Betti cohomology.
On an integral scheme they agree with the integral Betti–de Rham construction. -/
@[blueprint "componentwise_betti_hodge_facts"]
theorem componentwiseBettiHodgeFacts (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    let H := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
    let piece := componentwiseBettiHodgePiece X
    let conj := latticeConjugation (isBaseChange_ratTensorMap ℂ H)
    FiniteDimensional ℚ H ∧
      DirectSum.IsInternal piece ∧
      {pq | piece pq ≠ ⊥}.Finite ∧
      (∀ pq : ℤ × ℤ, (piece pq).map conj.toEquiv.toLinearMap = piece (pq.2, pq.1)) ∧
      (∀ [AlgebraicGeometry.IsIntegral X.left] (pq : ℤ × ℤ),
        piece pq = (canonicalRationalHodgeStructure X).piece pq) := by
  classical
  haveI : Module.Finite ℚ
      (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)) :=
    componentwiseBettiFiniteDimensional X
  haveI : Module.Finite ℂ
      (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) :=
    Module.Finite.base_change ℚ ℂ _
  have hAin : iSupIndep (componentwiseBettiHodgePiece X) :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (componentwiseBettiInternal X)).1
  haveI : Fintype {pq : ℤ × ℤ // componentwiseBettiHodgePiece X pq ≠ ⊥} :=
    hAin.fintypeNeBotOfFiniteDimensional
  refine ⟨componentwiseBettiFiniteDimensional X, componentwiseBettiInternal X,
    Set.finite_coe_iff.mpr (Finite.of_fintype _), fun pq => componentwiseBettiConj X pq,
    fun pq => componentwiseBettiIntegral X pq⟩

end HodgeAtoms.TwistInvariance
