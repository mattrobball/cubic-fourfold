module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.canonical_degree_hodge_pieces

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- Rational Betti classes in degree zero restrict to classes of type `(0,0)` on
every integral smooth projective open and closed subscheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.componentwise_degree_zero"]
theorem degreeZero_mem_componentwiseBettiHodgePiece
    (X : Over (Spec (CommRingCat.of ℂ)))
    (v : Cohomology ℚ (TopCat.of (ComplexPoint X)) 0) :
    (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ
      (fun k => Cohomology ℚ (TopCat.of (ComplexPoint X)) k) 0 v) ∈
      componentwiseBettiHodgePiece X (0, 0) := by
  simp only [componentwiseBettiHodgePiece, Submodule.mem_iInf, Submodule.mem_comap]
  intro Y i _ _ hI hS hP
  let := hI
  let := hS
  let := hP
  let S : ℕ → Type := fun k => Cohomology ℚ (TopCat.of (ComplexPoint Y)) k
  let w : S 0 := cohomologyMap ℚ 0 (TopCat.ofHom (Point.continuousMap i)) v
  have hdeg : (1 : ℂ) ⊗ₜ[ℚ] (DirectSum.lof ℚ ℕ S 0 w) ∈
      (LinearMap.range (DirectSum.lof ℚ ℕ S 0)).baseChange ℂ :=
    Submodule.tmul_mem_baseChange_of_mem 1 ⟨w, rfl⟩
  rw [Offline.canonicalDegreeHodgePieces Y 0] at hdeg
  have htype : (⨆ j : ↥(Finset.antidiagonal (0 : ℕ)),
      (canonicalRationalHodgeStructure Y).piece ((j.1.1 : ℤ), (j.1.2 : ℤ))) ≤
      (canonicalRationalHodgeStructure Y).piece (0, 0) := by
    refine iSup_le ?_
    rintro ⟨⟨p, q⟩, hpq⟩
    have hsum : p + q = 0 := Finset.mem_antidiagonal.mp hpq
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    simp [hp, hq]
  rw [LinearMap.baseChange_tmul, DirectSum.lmap_lof]
  exact htype hdeg

end HodgeAtoms.TwistInvariance
