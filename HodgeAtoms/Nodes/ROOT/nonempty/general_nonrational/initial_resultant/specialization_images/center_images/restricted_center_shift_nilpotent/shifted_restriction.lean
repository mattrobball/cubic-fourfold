module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import TauCeti.LinearAlgebra.Charpoly.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Defs

public section

namespace HodgeAtoms

/-- Identifying the columns of an ambient matrix on a subspace gives the shifted
nilpotence and characteristic polynomial of the resulting matrix in that basis. -/
theorem shiftedRestrictionOfBasisColumns
    {R K H I J : Type*} [CommRing R] [Field K] [AddCommGroup H] [Module K H]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (σ : R →+* K) (A : Matrix I I R) (c : R) (hA : IsNilpotent (A - c • 1))
    (b : Module.Basis I K H) (W : Submodule K H) (u : Module.Basis J K W)
    (P : Matrix J J K)
    (hcol : ∀ j, Matrix.toLin b b (A.map σ) (u j : H) = ∑ i, P i j • (u i : H)) :
    IsNilpotent (P - σ c • 1) ∧
      P.charpoly = (Polynomial.X - Polynomial.C (σ c)) ^ Fintype.card J := by
  letI : Module.Finite K W := Module.Finite.of_basis u
  let L := Matrix.toLin b b (A.map σ)
  have hmap : σ.mapMatrix (c • (1 : Matrix I I R)) = σ c • 1 := by
    ext i j
    by_cases h : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.one_apply, h]
  have hfull : IsNilpotent (L - σ c • 1) := by
    have hm := hA.map σ.mapMatrix
    rw [map_sub, hmap] at hm
    apply (LinearMap.isNilpotent_toMatrix_iff b _).mp
    simpa only [L, map_sub, map_smul, LinearMap.toMatrix_one, LinearMap.toMatrix_toLin,
      RingHom.mapMatrix_apply] using hm
  have hW : ∀ x ∈ W, L x ∈ W := by
    intro x hx
    let v : W := ⟨x, hx⟩
    have hv : x = ∑ i, (u.repr v i) • (u i : H) := by
      calc
        x = W.subtype v := rfl
        _ = W.subtype (∑ i, u.repr v i • u i) := congrArg W.subtype (u.sum_repr v).symm
        _ = ∑ i, (u.repr v i) • (u i : H) := by
          change W.subtype (∑ i, (u.repr v i) • u i) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          rfl
    rw [hv, map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul]
    apply W.smul_mem
    rw [show L (u i) = _ from hcol i]
    exact W.sum_mem fun k _ => W.smul_mem _ (u k).property
  have hshift : ∀ x ∈ W, (L - σ c • (1 : Module.End K H)) x ∈ W :=
    fun x hx => W.sub_mem (hW x hx) (W.smul_mem _ hx)
  have hrestrict : (L - σ c • (1 : Module.End K H)).restrict hshift =
      L.restrict hW - σ c • 1 := by
    ext x
    rfl
  have hn := Module.End.isNilpotent.restrict hshift hfull
  rw [hrestrict] at hn
  have hmat : LinearMap.toMatrix u u (L.restrict hW) = P := by
    ext i j
    have hcolW : L.restrict hW (u j) = ∑ k, P k j • u k := by
      apply Subtype.ext
      change L (u j : H) = W.subtype (∑ k, P k j • u k)
      rw [map_sum]
      simpa only [map_smul, Submodule.subtype_apply] using hcol j
    rw [LinearMap.toMatrix_apply, hcolW]
    simp [Finsupp.single_apply]
  constructor
  · have h := hn.map (LinearMap.toMatrixAlgEquiv u)
    rw [map_sub, map_smul, map_one] at h
    change IsNilpotent (LinearMap.toMatrix u u (L.restrict hW) - σ c • 1) at h
    simpa only [hmat] using h
  · rw [← hmat, LinearMap.charpoly_toMatrix,
      LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul _ _ hn, Module.finrank_eq_card_basis u]

end HodgeAtoms
