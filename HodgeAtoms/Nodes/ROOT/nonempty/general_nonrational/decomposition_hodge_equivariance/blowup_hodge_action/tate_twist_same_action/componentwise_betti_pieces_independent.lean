module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_restrictions_detect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_piece_restriction
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.CategoryTheory.Action.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms.TwistInvariance

/-- The componentwise Hodge pieces in total Betti cohomology are independent on a smooth
projective complex scheme. -/
@[blueprint "componentwise_betti_pieces_independent"]
theorem componentwiseBettiPiecesIndependent (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    iSupIndep (componentwiseBettiHodgePiece X) := by
  classical
  rw [iSupIndep_iff_forall_dfinsupp]
  intro pq x v hv
  apply Subtype.ext
  apply componentwiseBettiRestrictionsDetect (A := ℂ) X (x : _)
  intro Y i hO hC hI hS hP
  letI := hI
  letI := hS
  letI := hP
  let f :
      (ℂ ⊗[ℚ] (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type))) →ₗ[ℂ]
        (ℂ ⊗[ℚ]
          (⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Y)) k : Type))) :=
    (DirectSum.lmap (fun k : ℕ =>
      cohomologyMap ℚ k (TopCat.ofHom (Point.continuousMap i)))).baseChange ℂ
  let A := componentwiseBettiHodgePiece X
  let B := fun r : ℤ × ℤ => (canonicalRationalHodgeStructure Y).piece r
  let g : ∀ r : ℤ × ℤ, A r →ₗ[ℂ] B r := fun r =>
    LinearMap.codRestrict (B r) (f.comp (A r).subtype) (by
      intro z
      exact componentwiseBettiPiece_le_restriction X r Y i hO hC hI hS hP
        z.2)
  let v' : Π₀ r : ℤ × ℤ, ↥(B r) :=
    DFinsupp.mapRange.linearMap g v
  let vErase' : Π₀ r : ℤ × ℤ, ↥(B r) :=
    DFinsupp.mapRange.linearMap g (DFinsupp.erase pq v)
  have hvErase : DFinsupp.erase pq v' = vErase' := by
    ext r
    by_cases hr : r = pq
    · subst r
      simp [v', vErase']
    · simp [v', vErase', hr]
  have hx : f (x : _) ∈ B pq := by
    exact componentwiseBettiPiece_le_restriction X pq Y i hO hC hI hS hP
      x.property
  have hsum : DFinsupp.lsum ℕ (fun r => (B r).subtype)
      (DFinsupp.erase pq v') = f x := by
    rw [hvErase]
    calc
      DFinsupp.lsum ℕ (fun r => (B r).subtype) vErase' =
          DFinsupp.lsum ℕ (fun r => (B r).subtype.comp (g r))
            (DFinsupp.erase pq v) := by
              change DFinsupp.lsum ℕ (fun r => (B r).subtype)
                (DFinsupp.mapRange.linearMap g (DFinsupp.erase pq v)) = _
              rw [DFinsupp.sum_mapRange_index.linearMap]
      _ = f (DFinsupp.lsum ℕ (fun r => (A r).subtype) (DFinsupp.erase pq v)) := by
            have hcomp : ∀ r,
                (B r).subtype.comp (g r) = f.comp (A r).subtype := by
              intro r
              ext z
              rfl
            simp_rw [hcomp]
            have hlin :
                DFinsupp.lsum ℕ (fun r => f.comp (A r).subtype) =
                  f.comp (DFinsupp.lsum ℕ (fun r => (A r).subtype)) := by
              apply DFinsupp.lhom_ext'
              intro r
              ext z
              simp
            exact congrArg (fun L => L (DFinsupp.erase pq v)) hlin
      _ = f x := congrArg f hv
  have hlocal :=
    (iSupIndep_iff_forall_dfinsupp B).mp
      (canonicalRationalHodgeStructure Y).isInternal.submodule_iSupIndep pq ⟨f x, hx⟩ v' hsum
  exact congrArg Subtype.val hlocal

end HodgeAtoms.TwistInvariance
