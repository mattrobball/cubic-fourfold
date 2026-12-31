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

/-- On any finite-dimensional rational Hodge structure, a rational multilinear form whose
complexification is invariant under the complexified Hodge circle is invariant under the complex
points of the Hodge group. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariant_rational_form.rational_form_hodge_invariant"]
theorem rationalFormHodgeInvariant
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (n : ℕ)
    (F : MultilinearMap (RingHom.id ℚ) (fun _ : Fin n => H) ℚ) :
    let F_C := formStabilizerScalarExtension F ℂ
    (∀ (z : Circle) (v : Fin n → ℂ ⊗[ℚ] H),
      F_C (fun i =>
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
          ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
            (CircleAction.circle_action D z)).trans
            (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))) (v i)) = F_C v) →
    letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)) :=
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).mon
    ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X)
      (v : Fin n → ℂ ⊗[ℚ] H),
      F_C (fun i => hodgeGroupComplexPointActionHom H D p (v i)) = F_C v := by
  classical
  intro F_C hCircle p v
  let d := Module.finrank ℚ H
  let b := Module.finBasis ℚ H
  let B := Algebra.TensorProduct.basis ℂ b
  let T (a : Fin n → Fin d) (_ : Fin 1) := F (fun j => b (a j))
  let U : (Fin n → Fin d → ℂ) →ₘₗ[ℂ] (Fin 1 → ℂ) :=
    (Basis.multilinearMap (fun _ : Fin n => Pi.basisFun ℂ (Fin d))
      (Pi.basisFun ℂ (Fin 1))).repr.symm
      (Finsupp.equivFunOnFinite.symm fun ak => algebraMap ℚ ℂ (T ak.1 ak.2))
  have hU (w : Fin n → Fin d → ℂ) (k : Fin 1) :
      U w k = ∑ a : Fin n → Fin d, (∏ j, w j (a j)) * algebraMap ℚ ℂ (T a k) := by
    simp only [U, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype, zero_smul, implies_true, Finsupp.equivFunOnFinite_symm_apply_apply,
      sum_apply, smul_apply, Basis.multilinearMap_apply_apply,
      Pi.basisFun_repr, Pi.basisFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Fin.eq_zero k, mul_comm]
  let ρ (A : CommAlgCat ℚ) : Matrix.GeneralLinearGroup (Fin d) A →*
      Matrix.GeneralLinearGroup (Fin 1) A := 1
  have hY (A : CommAlgCat ℚ) (q : WithConv
      (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ d →ₐ[ℚ] A)) (k l : Fin 1) :
      ρ A (TauCeti.GeneralLinear.pointsMulEquiv d q) k l = q.ofConv (1 :
        TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ d) := by
    simp [ρ, Subsingleton.elim k l]
  have hFC (w : Fin n → ℂ ⊗[ℚ] H) (k : Fin 1) :
      F_C w = U (fun j => B.equivFun (w j)) k := by
    simp only [F_C, hU, T, formStabilizerScalarExtension, sum_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply, smul_eq_mul,
      B, b, Module.Basis.coord_apply, Module.Basis.equivFun_apply]
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    rfl
  have hAct (g : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H)) (w : ℂ ⊗[ℚ] H) :
      (B.toGL g : Matrix (Fin d) (Fin d) ℂ).mulVec (B.equivFun w) = B.equivFun (g w) := by
    simpa only [Module.Basis.coe_toGL, Module.Basis.equivFun_apply, LinearEquiv.coe_toLinearMap]
      using g.toLinearMap.toMatrix_mulVec_repr B B w
  have hTriv (g : Matrix.GeneralLinearGroup (Fin d) ℂ) (w : Fin 1 → ℂ) :
      (ρ (CommAlgCat.of ℚ ℂ) g : Matrix (Fin 1) (Fin 1) ℂ).mulVec w = w := by
    simp [ρ]
  let G := TauCeti.GeneralLinear.schemePointsMulEquiv d ℂ
    (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom)
  have hMat (w : Fin n → Fin d → ℂ) :
      U (fun j => (G : Matrix (Fin d) (Fin d) ℂ).mulVec (w j)) =
        (ρ (CommAlgCat.of ℚ ℂ) G : Matrix (Fin 1) (Fin 1) ℂ).mulVec (U w) := by
    refine hodgeMatrixTensorEquivariance H D n 1 T ρ (fun _ _ => 1) hY ?_ p w
    intro z
    rw [hodgeCircleComplexMatrix H D (Module.finBasis ℚ H) z]
    intro w
    funext k
    rw [hTriv]
    let w' : Fin n → ℂ ⊗[ℚ] H := fun j => B.equivFun.symm (w j)
    have hw (j : Fin n) : B.equivFun (w' j) = w j := B.equivFun.apply_symm_apply _
    let c := (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H).symm.trans
      ((LinearEquiv.baseChange ℝ ℂ (ℝ ⊗[ℚ] H) (ℝ ⊗[ℚ] H)
        (CircleAction.circle_action D z)).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℝ ℂ ℂ H))
    change U (fun j => (B.toGL c : Matrix (Fin d) (Fin d) ℂ).mulVec (w j)) k = U w k
    calc
      _ = F_C (fun j => c (w' j)) := by
        rw [hFC _ k]
        simp only [← hAct, hw]
      _ = F_C w' := hCircle z w'
      _ = _ := by rw [hFC _ k]; simp only [hw]
  let g := hodgeGroupComplexPointActionHom H D p
  have hg : B.toGL g = G := by
    change B.toGL (B.toGL.symm _) = _
    exact B.toGL.apply_symm_apply _
  rw [← hg] at hMat
  have hv := hMat (fun j => B.equivFun (v j))
  rw [hTriv] at hv
  change F_C (fun j => g (v j)) = F_C v
  simpa only [hAct, ← hFC _ 0] using congrFun hv 0

end HodgeAtoms
