module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

public section

namespace HodgeAtoms

/-- Conjugating the entrywise image of a matrix to a base block and a finite family of
center blocks gives the coefficientwise characteristic-polynomial product. The source
and target coordinate types may have different indices. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.block_charpoly"]
theorem charpoly_of_conj_base_center_blocks
    {Rt Ry Rz S It Iy Iz J : Type*}
    [CommRing Rt] [CommRing Ry] [CommRing Rz] [CommRing S]
    [Fintype It] [Fintype Iy] [Fintype Iz] [Fintype J]
    [DecidableEq It] [DecidableEq Iy] [DecidableEq Iz] [DecidableEq J]
    (T : Matrix It It Rt) (Y : Matrix Iy Iy Ry) (Z : Matrix Iz Iz Rz)
    (ψt : Rt →+* S) (ψy : Ry →+* S) (ψz : J → Rz →+* S)
    (e : (It → S) ≃ₗ[S] ((Iy ⊕ (Iz × J)) → S))
    (h : e.conj (T.map ψt).mulVecLin =
      (Matrix.fromBlocks (Y.map ψy) 0 0
        (Matrix.blockDiagonal fun j => Z.map (ψz j))).mulVecLin) :
    T.charpoly.map ψt = Y.charpoly.map ψy * ∏ j, Z.charpoly.map (ψz j) := by
  let B : J → Matrix Iz Iz S := fun j => Z.map (ψz j)
  have hc : (Matrix.blockDiagonal B).charmatrix =
      Matrix.blockDiagonal (fun j => (B j).charmatrix) := by
    ext ⟨i, a⟩ ⟨k, b⟩ : 1
    by_cases hab : a = b
    · subst b
      by_cases hik : i = k
      · subst k
        simp
      · have hpair : (i, a) ≠ (k, a) := fun h => hik (congrArg Prod.fst h)
        simp [Matrix.charmatrix_apply_ne, hik, hpair]
    · have hpair : (i, a) ≠ (k, b) := fun h => hab (congrArg Prod.snd h)
      simp [Matrix.charmatrix_apply_ne, hpair, Matrix.blockDiagonal_apply_ne, hab]
  have hblocks : (Matrix.blockDiagonal B).charpoly = ∏ j, (B j).charpoly := by
    simp only [Matrix.charpoly, hc, Matrix.det_blockDiagonal]
  calc
    T.charpoly.map ψt = (e.conj (T.map ψt).mulVecLin).charpoly := by
      rw [LinearEquiv.charpoly_conj, Matrix.charpoly_mulVecLin, Matrix.charpoly_map]
    _ = _ := by
      rw [h, Matrix.charpoly_mulVecLin, Matrix.charpoly_fromBlocks_zero₁₂]
      change (Y.map ψy).charpoly * (Matrix.blockDiagonal B).charpoly = _
      simp only [hblocks, B, Matrix.charpoly_map]

end HodgeAtoms
