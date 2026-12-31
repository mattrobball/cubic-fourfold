module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.hodge_subspace_stabilizer.projective_space_de_rham_hodge_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_integral
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- On complex projective n-space, every nonzero Hodge piece of the canonical Betti Hodge structure is diagonal. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance.child5"]
lemma projectiveDiagonal : ∀ n : ℕ,
    let Xn := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
    let hP : IsProjective Xn.hom := ((geometricHodgeFacts).2 n).2
    let hS : Smooth Xn.hom := by
      have hdim : SmoothOfRelativeDimension n Xn.hom :=
        HodgeAtoms.projective_space_smooth_relative_dimension n
      exact SmoothOfRelativeDimension.smooth n Xn.hom
    letI : Smooth Xn.hom := hS
    letI : IsProjective Xn.hom := hP
    let H := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Xn)) k : Type)
    letI : FiniteDimensional ℚ H := (componentwiseBettiHodgeFacts Xn).1
    let D : RationalHodgeStructure H := smoothProjectiveBettiHodgeStructure Xn
    ∀ pq : ℤ × ℤ, D.piece pq ≠ ⊥ → pq.1 = pq.2 := by
  classical
  intro n
  dsimp only
  let X := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
  let hI : AlgebraicGeometry.IsIntegral X.left := ((geometricHodgeFacts).2 n).1
  let hP : IsProjective X.hom := ((geometricHodgeFacts).2 n).2
  let hS : Smooth X.hom := by
    have hdim : SmoothOfRelativeDimension n X.hom :=
      HodgeAtoms.projective_space_smooth_relative_dimension n
    exact SmoothOfRelativeDimension.smooth n X.hom
  letI : AlgebraicGeometry.IsIntegral X.left := hI
  letI : Smooth X.hom := hS
  letI : IsProjective X.hom := hP
  let H := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
  letI : FiniteDimensional ℚ H := (componentwiseBettiHodgeFacts X).1
  intro pq hpq
  by_contra hne
  have hcan : (canonicalRationalHodgeStructure X).piece pq = ⊥ := by
    rcases pq with ⟨p, q⟩
    change p ≠ q at hne
    by_cases h : 0 ≤ p ∧ 0 ≤ q
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le h.2
      have hab : a ≠ b := by exact_mod_cast hne
      have hsum : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega
      change (if 0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) then
        ((hodgePiece X (a : ℤ) (b : ℤ) (((a : ℤ) + (b : ℤ)).toNat : ℤ)).map
          (DirectSum.lof ℂ ℕ (fun k => DeRhamHypercohomology X (k : ℤ))
            ((a : ℤ) + (b : ℤ)).toNat)).comap (totalBettiToDeRham X)
        else ⊥) = ⊥
      split_ifs
      · rw [hsum, HodgeAtoms.Offline.projectiveSpaceDeRhamHodgeDiagonal n a b hab,
          Submodule.map_bot, Submodule.comap_bot]
        exact LinearMap.ker_eq_bot.mpr (totalBettiToDeRham_bijective X).1
    · simp [canonicalRationalHodgeStructure, h]
  have hEq : componentwiseBettiHodgePiece X pq =
      (canonicalRationalHodgeStructure X).piece pq := componentwiseBettiIntegral X pq
  have hbot : componentwiseBettiHodgePiece X pq = ⊥ := by rw [hEq, hcan]
  change componentwiseBettiHodgePiece X pq ≠ ⊥ at hpq
  exact hpq hbot

end HodgeAtoms.TwistInvariance

end
