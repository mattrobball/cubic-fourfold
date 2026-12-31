module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_circle_complex_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_matrix_tensor_equivariance
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.form_stabilizer_scheme.form_stabilizer_data_exists_public.formStabilizerScalarExtension

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms

/-- Hodge tensors are fixed by the Hodge group. Let `H` be a finite-dimensional rational vector
space with a rational Hodge structure `D`, and let `F : H^n → H` be a rational multilinear map
(`n = 0` allowed). Let `F_C` be its complexification, computed through the canonical rational
basis `b` of `H` as `F_C v = ∑_k (b.coord k ∘ F)_C v • (1 ⊗ b k)`. If `F_C` commutes with the
complexified Hodge circle action `c(z)` for every `z` on the unit circle, that is
`F_C (c(z) v_1, …, c(z) v_n) = c(z) (F_C v)`, then `F_C` commutes in the same way with the action
of every complex scheme point of the Hodge group of `(H, D)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.hodge_tensor_equivariance"]
theorem hodgeTensorEquivariance
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (n : ℕ)
    (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) H) :
    let b := Module.finBasis ℚ H
    let F_C : (Fin n → ℂ ⊗[ℚ] H) → ℂ ⊗[ℚ] H := fun v =>
      ∑ k, formStabilizerScalarExtension ((b.coord k).compMultilinearMap F) ℂ v •
        ((1 : ℂ) ⊗ₜ[ℚ] b k)
    let c : Circle → (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H) := fun z =>
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
        ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
          (CircleAction.circle_action D z)).trans
          (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))
    (∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H), F_C (fun i => c z (v i)) = c z (F_C v)) →
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
    ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X)
      (v : Fin n → ℂ ⊗[ℚ] H),
      F_C (fun i => hodgeGroupComplexPointActionHom H D p (v i)) =
        hodgeGroupComplexPointActionHom H D p (F_C v) := by
  classical
  intro b F_C c hCircle p v
  let d := Module.finrank ℚ H
  let B := Algebra.TensorProduct.basis ℂ b
  let T (a : Fin n → Fin d) (k : Fin d) := b.coord k (F fun j => b (a j))
  let U : (Fin n → Fin d → ℂ) →ₘₗ[ℂ] (Fin d → ℂ) :=
    (Basis.multilinearMap (fun _ : Fin n => Pi.basisFun ℂ (Fin d))
      (Pi.basisFun ℂ (Fin d))).repr.symm
      (Finsupp.equivFunOnFinite.symm fun ak => algebraMap ℚ ℂ (T ak.1 ak.2))
  have hU (w : Fin n → Fin d → ℂ) (k : Fin d) :
      U w k = ∑ a : Fin n → Fin d, (∏ j, w j (a j)) * algebraMap ℚ ℂ (T a k) := by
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
  let Y (k l : Fin d) : TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ d :=
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv ℚ d
      (TauCeti.GeneralLinear.coordinateRingMap ℚ d (MvPolynomial.X (k, l)))
  have hY (A : CommAlgCat ℚ) (q : WithConv
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ d →ₐ[ℚ] A)) (k l : Fin d) :
      TauCeti.GeneralLinear.pointsMulEquiv d q k l = q.ofConv (Y k l) := by
    rw [TauCeti.GeneralLinear.pointsMulEquiv_apply, TauCeti.GeneralLinear.pointToGeneralLinear_apply]
  have hFC (w : Fin n → ℂ ⊗[ℚ] H) :
      B.equivFun (F_C w) = U (fun j => B.equivFun (w j)) := by
    funext k
    change B.coord k (F_C w) = _
    dsimp only [F_C]
    rw [map_sum, Finset.sum_eq_single k]
    · rw [← Algebra.TensorProduct.basis_apply, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
      simp only [hU, T, formStabilizerScalarExtension, sum_apply,
        MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, smul_eq_mul,
        LinearMap.compMultilinearMap_apply, Module.Basis.coord_apply, Module.Basis.equivFun_apply,
        B, b]
      refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
      rfl
    · intro l _ hl
      rw [← Algebra.TensorProduct.basis_apply, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, ite_eq_right hl, smul_zero]
    · simp
  have hAct (g : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H)) (w : ℂ ⊗[ℚ] H) :
      (B.toGL g : Matrix (Fin d) (Fin d) ℂ).mulVec (B.equivFun w) = B.equivFun (g w) := by
    simpa only [Module.Basis.coe_toGL, Module.Basis.equivFun_apply, LinearEquiv.coe_toLinearMap]
      using g.toLinearMap.toMatrix_mulVec_repr B B w
  let G := TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ
    (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom)
  have hMat (w : Fin n → Fin d → ℂ) :
      U (fun j => (G : Matrix (Fin d) (Fin d) ℂ).mulVec (w j)) =
        (G : Matrix (Fin d) (Fin d) ℂ).mulVec (U w) := by
    refine hodgeMatrixTensorEquivariance H D n d T (fun _ => MonoidHom.id _) Y hY ?_ p w
    intro z
    rw [hodgeCircleComplexMatrix H D (Module.finBasis ℚ H) z]
    intro a
    let a' : Fin n → ℂ ⊗[ℚ] H := fun j => B.equivFun.symm (a j)
    have ha (j : Fin n) : B.equivFun (a' j) = a j := B.equivFun.apply_symm_apply _
    change U (fun j => (B.toGL (c z) : Matrix (Fin d) (Fin d) ℂ).mulVec (a j)) =
      (B.toGL (c z) : Matrix (Fin d) (Fin d) ℂ).mulVec (U a)
    calc
      _ = B.equivFun (F_C (fun j => c z (a' j))) := by
        simp only [hFC, ← hAct, ha]
      _ = B.equivFun (c z (F_C a')) := congrArg B.equivFun (hCircle z a')
      _ = _ := by rw [← hAct, hFC]; simp only [ha]
  let g := hodgeGroupComplexPointActionHom H D p
  have hg : B.toGL g = G := by
    change B.toGL (B.toGL.symm _) = _
    exact B.toGL.apply_symm_apply _
  apply B.equivFun.injective
  change B.equivFun (F_C (fun j => g (v j))) = B.equivFun (g (F_C v))
  rw [hFC, ← hAct, hFC]
  rw [← hg] at hMat
  simpa only [hAct] using hMat (fun j => B.equivFun (v j))

end HodgeAtoms

end
