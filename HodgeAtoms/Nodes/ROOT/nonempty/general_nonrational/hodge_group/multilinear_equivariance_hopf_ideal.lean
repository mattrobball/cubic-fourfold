module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability

@[expose] public section

open MvPolynomial WithConv
open TauCeti.GeneralLinear

universe u

namespace HodgeAtoms

/-- Equivariance of a multilinear map into an algebraic representation is cut out by a Hopf
ideal, using its basis coordinates. -/
@[blueprint "multilinear_equivariance_hopf_ideal"]
theorem multilinearEquivarianceHopfIdeal (R : Type u) [CommRing R] (d e n : ℕ)
    (T : (Fin n → Fin d) → Fin e → R)
    (ρ : ∀ A : CommAlgCat.{u} R,
      Matrix.GeneralLinearGroup (Fin d) A →* Matrix.GeneralLinearGroup (Fin e) A)
    (Y : Fin e → Fin e → coordinateHopfAlgebra R d)
    (hY : ∀ (A : CommAlgCat.{u} R)
      (p : WithConv (coordinateHopfAlgebra R d →ₐ[R] A)) (k l : Fin e),
      (ρ A (pointsMulEquiv d p)) k l = p.ofConv (Y k l)) :
    ∃ J : TauCeti.HopfIdeal R (coordinateHopfAlgebra R d),
      ∀ (A : CommAlgCat.{u} R) (p : WithConv (coordinateHopfAlgebra R d →ₐ[R] A)),
        let g := pointsMulEquiv d p
        let U : (Fin n → Fin d → A) →ₘₗ[A] (Fin e → A) :=
          (Basis.multilinearMap (fun _ : Fin n => Pi.basisFun A (Fin d))
            (Pi.basisFun A (Fin e))).repr.symm
            (Finsupp.equivFunOnFinite.symm fun ak => algebraMap R A (T ak.1 ak.2))
        J.toIdeal ≤ RingHom.ker p.ofConv ↔
          ∀ v, U (fun j => (g : Matrix (Fin d) (Fin d) A).mulVec (v j)) =
            (ρ A g : Matrix (Fin e) (Fin e) A).mulVec (U v) := by
  classical
  let L := coordinateHopfAlgebra R d
  let X (i j : Fin d) : L := coordinateHopfAlgebraAlgEquiv R d
    (coordinateRingMap R d (MvPolynomial.X (i, j)))
  let eqn (i : Fin n → Fin d) (k : Fin e) : L :=
    (∑ a : Fin n → Fin d, (∏ j, X (a j) (i j)) * algebraMap R L (T a k)) -
      ∑ l, Y k l * algebraMap R L (T i l)
  let I : Ideal L := Ideal.span (Set.range fun ik : (Fin n → Fin d) × Fin e => eqn ik.1 ik.2)
  let U (A : CommAlgCat.{u} R) : (Fin n → Fin d → A) →ₘₗ[A] (Fin e → A) :=
    (Basis.multilinearMap (fun _ : Fin n => Pi.basisFun A (Fin d))
      (Pi.basisFun A (Fin e))).repr.symm
      (Finsupp.equivFunOnFinite.symm fun ak => algebraMap R A (T ak.1 ak.2))
  let P (A : CommAlgCat.{u} R) (g : Matrix.GeneralLinearGroup (Fin d) A) : Prop :=
    ∀ v, U A (fun j => (g : Matrix (Fin d) (Fin d) A).mulVec (v j)) =
      (ρ A g : Matrix (Fin e) (Fin e) A).mulVec (U A v)
  let S (A : CommAlgCat.{u} R) : Subgroup (Matrix.GeneralLinearGroup (Fin d) A) :=
    { carrier := {g | P A g}
      one_mem' := by
        change P A 1
        intro v
        simp
      mul_mem' := by
        intro g h hg hh
        change P A (g * h)
        intro v
        change P A g at hg
        change P A h at hh
        simp only [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
        rw [hg, hh]
      inv_mem' := by
        intro g hg
        change P A g at hg
        intro v
        have hv := hg (fun j => (↑(g⁻¹) : Matrix (Fin d) (Fin d) A).mulVec (v j))
        simp only [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] at hv
        change U A (fun j => (↑(g⁻¹) : Matrix (Fin d) (Fin d) A).mulVec (v j)) = _
        rw [hv, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec] }
  let S' (A : CommAlgCat.{u} R) : Subgroup (WithConv (L →ₐ[R] A)) :=
    (S A).comap (pointsMulEquiv d).toMonoidHom
  have hS (A : CommAlgCat.{u} R) (p : WithConv (L →ₐ[R] A)) :
      p ∈ S' A ↔ I ≤ RingHom.ker p.ofConv := by
    let g := pointsMulEquiv d p
    let B := Pi.basisFun A (Fin d)
    have hU (v : Fin n → Fin d → A) (k : Fin e) :
        U A v k = ∑ a : Fin n → Fin d, (∏ j, v j (a j)) * algebraMap R A (T a k) := by
      simp only [U, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype, zero_smul, implies_true, Finsupp.equivFunOnFinite_symm_apply_apply,
        sum_apply, smul_apply, Basis.multilinearMap_apply_apply,
        Pi.basisFun_repr, Pi.basisFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [mul_comm]
      · intro l _ hl
        simp [Pi.single_eq_of_ne (Ne.symm hl)]
      · simp
    have hUnit (i : Fin n → Fin d) (k : Fin e) :
        U A (fun j => B (i j)) k = algebraMap R A (T i k) := by
      rw [hU]
      rw [Finset.sum_eq_single i]
      · simp [B, Pi.basisFun_apply]
      · intro a _ ha
        obtain ⟨j, hj⟩ : ∃ j, a j ≠ i j := by
          by_contra! h
          exact ha (funext h)
        rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
        simp [B, Pi.basisFun_apply, Pi.single_eq_of_ne hj]
      · simp
    have hCol (s : Fin d) :
        (g : Matrix (Fin d) (Fin d) A).mulVec (B s) = fun i => g i s := by
      simp only [B, Pi.basisFun_apply, Matrix.mulVec_single_one]
      rfl
    have hX (i j : Fin d) : p.ofConv (X i j) = g i j := by
      rw [show g = pointsMulEquiv d p from rfl, pointsMulEquiv_apply,
        pointToGeneralLinear_apply]
    have hEval (i : Fin n → Fin d) (k : Fin e) :
        p.ofConv (eqn i k) =
          U A (fun j => (g : Matrix (Fin d) (Fin d) A).mulVec (B (i j))) k -
            ((ρ A g : Matrix (Fin e) (Fin e) A).mulVec (U A (fun j => B (i j)))) k := by
      rw [hU]
      simp only [eqn, map_sub, map_sum, map_mul, map_prod, AlgHom.commutes, hX,
        ← hY, hCol]
      change _ = (∑ a : Fin n → Fin d, (∏ j, g (a j) (i j)) * algebraMap R A (T a k)) -
        ∑ l, ρ A g k l * U A (fun j => B (i j)) l
      simp only [hUnit, g]
    change P A g ↔ _
    dsimp only [I]
    rw [Ideal.span_le]
    simp only [Set.range_subset_iff, SetLike.mem_coe, RingHom.mem_ker, Prod.forall,
      hEval, sub_eq_zero]
    constructor
    · intro h i k
      exact congrFun (h (fun j => B (i j))) k
    · intro h v
      have hm : (U A).compLinearMap (fun _ => (g : Matrix (Fin d) (Fin d) A).mulVecLin) =
          (ρ A g : Matrix (Fin e) (Fin e) A).mulVecLin.compMultilinearMap (U A) := by
        refine Module.Basis.ext_multilinear (fun _ => B) fun i => ?_
        funext k
        simpa only [MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply,
          Matrix.mulVecLin_apply] using h i k
      simpa only [MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply,
        Matrix.mulVecLin_apply] using MultilinearMap.congr_fun hm v
  refine ⟨TauCeti.HopfIdeal.ofIdealOfPointsSubgroup I S' hS, fun A p => ?_⟩
  rw [TauCeti.HopfIdeal.ofIdealOfPointsSubgroup_toIdeal]
  exact (hS A p).symm

end HodgeAtoms
