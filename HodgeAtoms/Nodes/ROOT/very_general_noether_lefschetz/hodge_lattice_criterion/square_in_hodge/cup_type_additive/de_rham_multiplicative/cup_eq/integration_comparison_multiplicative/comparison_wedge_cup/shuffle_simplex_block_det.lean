module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.Geometry.Convex.FullSimplex
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_volume_preserving
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_simplex_tail_coordinates
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.full_simplex_tail_equiv
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Determinant

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- Block determinant of a shuffle simplex: the endomorphism obtained from the
volume-preserving shuffle simplex map followed by the inverse block split has
determinant equal to the sign of any permutation satisfying the threshold
equivalences of the path. -/
@[blueprint "HodgeAtoms.shuffleSimplex_block_det"]
theorem shuffleSimplex_block_det {p q : ℕ}
    (x : {y : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋p + q⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val})
    (σ : Equiv.Perm (Fin (p + q)))
    (hσ1 : ∀ i j, (σ.symm (Fin.castAdd q j)).val < i.val ↔
      j.val < (x.val.1 i).val)
    (hσ2 : ∀ i j, (σ.symm (Fin.natAdd p j)).val < i.val ↔
      j.val < (x.val.2 i).val) :
    ∃ L : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q)),
      (∀ z, EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)
          ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm) (L z))
          = (TauCeti.simplexMapAmbient x.val.1 z,
            TauCeti.simplexMapAmbient x.val.2 z)) ∧
      LinearMap.det L.toLinearMap = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  obtain ⟨Tn, hTn, hTndet, -⟩ := fullSimplex_tailEquiv (p + q)
  obtain ⟨Tp, hTp, hTpdet, -⟩ := fullSimplex_tailEquiv p
  obtain ⟨Tq, hTq, hTqdet, -⟩ := fullSimplex_tailEquiv q
  obtain ⟨L0, hL0, -⟩ := shuffleSimplex_volumePreserving x
  set Bsplit : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finSumFinEquiv (m := p) (n := q)).symm).toLinearEquiv.trans
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)).toLinearEquiv
    with hBsplit
  set L : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q)) :=
    L0.trans Bsplit.symm with hLdef
  have hpair : ∀ z, Bsplit (L z) =
      (TauCeti.simplexMapAmbient x.val.1 z, TauCeti.simplexMapAmbient x.val.2 z) := by
    intro z
    have hz : Bsplit (L z) = L0 z := by simp [hLdef]
    rw [hz, hL0 z]
  set Pσ : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toLinearEquiv with hPσ
  set S : EuclideanSpace ℝ (Fin (p + q)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q)) :=
    Bsplit.trans ((Tp.prodCongr Tq).trans Bsplit.symm) with hS
  have hkeyapply : ∀ z, S (L z) = Pσ (Tn z) := by
    intro z
    apply EquivLike.injective Bsplit
    have hleft : Bsplit (S (L z)) =
        (Tp (TauCeti.simplexMapAmbient x.val.1 z),
          Tq (TauCeti.simplexMapAmbient x.val.2 z)) := by
      simp [hS, hpair z]
    have hright1 : ∀ j : Fin p, (Bsplit (Pσ (Tn z))).1 j =
        Tn z (σ.symm (Fin.castAdd q j)) := by
      intro j
      simp [hBsplit, hPσ]
    have hright2 : ∀ j : Fin q, (Bsplit (Pσ (Tn z))).2 j =
        Tn z (σ.symm (Fin.natAdd p j)) := by
      intro j
      simp [hBsplit, hPσ]
    rw [hleft]
    apply Prod.ext
    · ext j
      rw [hTp, hright1 j, hTn]
      exact shuffleSimplex_tailCoordinates x.val.1
        (fun j => σ.symm (Fin.castAdd q j)) hσ1 z j
    · ext j
      rw [hTq, hright2 j, hTn]
      exact shuffleSimplex_tailCoordinates x.val.2
        (fun j => σ.symm (Fin.natAdd p j)) hσ2 z j
  have hdetP : LinearMap.det Pσ.toLinearMap = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
    let b := (EuclideanSpace.basisFun (Fin (p + q)) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b Pσ.toLinearMap =
        Equiv.Perm.permMatrix ℝ σ.symm := by
      ext i j
      simp [b, hPσ, LinearMap.toMatrix_apply, Equiv.symm_apply_eq]
    have h := LinearMap.det_toMatrix b Pσ.toLinearMap
    rw [hmat, Matrix.det_permutation, Equiv.Perm.sign_symm] at h
    exact h.symm
  have hdetS : LinearMap.det S.toLinearMap = 1 := by
    have h1 : LinearMap.det S.toLinearMap =
        LinearMap.det (Tp.prodCongr Tq).toLinearMap := by
      have h := LinearMap.det_conj (Tp.prodCongr Tq).toLinearMap Bsplit.symm
      have hSeq : S.toLinearMap =
          Bsplit.symm.toLinearMap.comp
            ((Tp.prodCongr Tq).toLinearMap.comp Bsplit.toLinearMap) := by
        ext z
        simp [hS]
      rw [hSeq]
      have hcomp : (Bsplit.symm.toLinearMap.comp
            ((Tp.prodCongr Tq).toLinearMap.comp Bsplit.toLinearMap)) =
          (Bsplit.symm.toLinearMap.comp (Tp.prodCongr Tq).toLinearMap).comp
            Bsplit.symm.symm.toLinearMap := by
        simp [LinearMap.comp_assoc]
      rw [hcomp]
      exact h
    rw [h1]
    have h2 : (Tp.prodCongr Tq).toLinearMap =
        LinearMap.prodMap Tp.toLinearMap Tq.toLinearMap := by
      apply LinearMap.ext
      intro z
      simp
    rw [h2, LinearMap.det_prodMap, hTpdet, hTqdet, mul_one]
  have hcomp : S.toLinearMap.comp L.toLinearMap =
      Pσ.toLinearMap.comp Tn.toLinearMap := by
    ext z : 1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    exact hkeyapply z
  have hdet : LinearMap.det S.toLinearMap * LinearMap.det L.toLinearMap =
      LinearMap.det Pσ.toLinearMap * LinearMap.det Tn.toLinearMap := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp, hcomp]
  rw [hdetS, hTndet, hdetP] at hdet
  simp only [one_mul, mul_one] at hdet
  refine ⟨L, ?_, hdet⟩
  intro z
  exact hpair z

end HodgeAtoms
