module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.hodge_group_kills_hopf_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.multilinear_equivariance_hopf_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group

@[expose] public section

open CategoryTheory AlgebraicGeometry WithConv
open TauCeti.GeneralLinear
open scoped CategoryTheory MonObj

universe u

namespace HodgeAtoms

/-- The Hodge-group action preserves every rational multilinear intertwiner for the circle,
in basis coordinates, for any algebraic target representation of the ambient general linear
group. -/
@[blueprint "hodge_matrix_tensor_equivariance"]
theorem hodgeMatrixTensorEquivariance
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (n e : ℕ) :
    let d := Module.finrank ℚ H
    ∀ (T : (Fin n → Fin d) → Fin e → ℚ)
      (ρ : ∀ A : CommAlgCat ℚ,
        Matrix.GeneralLinearGroup (Fin d) A →* Matrix.GeneralLinearGroup (Fin e) A)
      (Y : Fin e → Fin e → coordinateHopfAlgebra ℚ d),
    (∀ (A : CommAlgCat ℚ)
      (q : WithConv (coordinateHopfAlgebra ℚ d →ₐ[ℚ] A)) (k l : Fin e),
      (ρ A (pointsMulEquiv d q)) k l = q.ofConv (Y k l)) →
    let U : (Fin n → Fin d → ℂ) →ₘₗ[ℂ] (Fin e → ℂ) :=
      (Basis.multilinearMap (fun _ : Fin n => Pi.basisFun ℂ (Fin d))
        (Pi.basisFun ℂ (Fin e))).repr.symm
        (Finsupp.equivFunOnFinite.symm fun ak => algebraMap ℚ ℂ (T ak.1 ak.2))
    let equivariant (g : Matrix.GeneralLinearGroup (Fin d) ℂ) : Prop :=
      ∀ v, U (fun j => (g : Matrix (Fin d) (Fin d) ℂ).mulVec (v j)) =
        (ρ (CommAlgCat.of ℚ ℂ) g : Matrix (Fin e) (Fin e) ℂ).mulVec (U v)
    (∀ z : Circle, equivariant
      (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
        ((Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H)).toGL
          (CircleAction.circle_action D z)))) →
    ∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Subobject.underlying.obj (Offline.hodgeGroup H D).1).X),
      equivariant (schemePointsMulEquiv d ℂ (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom)) := by
  intro d T ρ Y hY U equivariant hCircle p
  obtain ⟨J, hJ⟩ := multilinearEquivarianceHopfIdeal ℚ d e n T ρ Y hY
  let φ : ℝ →ₐ[ℚ] ℂ := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have hReal (z : Circle) : J.toIdeal ≤ RingHom.ker
      ((groupSchemePointMulEquiv d ℝ).symm
        (Offline.circleActionRealSchemePoint H d (Module.finBasis ℚ H) D z)).ofConv := by
    let q := (groupSchemePointMulEquiv d ℝ).symm
      (Offline.circleActionRealSchemePoint H d (Module.finBasis ℚ H) D z)
    have hMatrix : pointsMulEquiv d (AlgHom.mapValue φ q) =
        Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ)
          ((Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H)).toGL
            (CircleAction.circle_action D z)) := by
      rw [pointsMulEquiv_mapValue]
      congr 1
      rw [← schemePointsMulEquiv_groupSchemePointMulEquiv d ℝ q,
        show groupSchemePointMulEquiv d ℝ q =
          Offline.circleActionRealSchemePoint H d (Module.finBasis ℚ H) D z from
          MulEquiv.apply_symm_apply _ _]
      rw [Offline.circleActionRealSchemePoint, MulEquiv.apply_symm_apply]
    have hz := (hJ (CommAlgCat.of ℚ ℂ) (AlgHom.mapValue φ q)).mpr (by
      change equivariant (pointsMulEquiv d (AlgHom.mapValue φ q))
      rw [hMatrix]
      exact hCircle z)
    intro x hx
    apply RingHom.mem_ker.mpr
    apply Complex.ofReal_injective
    change φ (q.ofConv x) = φ 0
    rw [map_zero]
    simpa only [RingHom.mem_ker, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply] using hz hx
  let q := (groupSchemePointMulEquiv d ℂ).symm
    (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom)
  have hMq : schemePointsMulEquiv d ℂ (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom) =
      pointsMulEquiv d q := by
    rw [← schemePointsMulEquiv_groupSchemePointMulEquiv d ℂ q]
    exact congrArg (schemePointsMulEquiv d ℂ) (MulEquiv.apply_symm_apply _ _).symm
  rw [hMq]
  exact (hJ (CommAlgCat.of ℚ ℂ) q).mp (hodgeGroupKillsHopfIdeal H D J hReal ℂ p)

end HodgeAtoms
