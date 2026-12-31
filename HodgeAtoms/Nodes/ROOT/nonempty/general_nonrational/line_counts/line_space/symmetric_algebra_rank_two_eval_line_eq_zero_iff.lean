module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.binary_homogeneous_aeval_one_X_eq_zero_iff

public section

namespace HodgeAtoms

universe u v

/-- For a homogeneous element of the symmetric algebra of the dual of a free module of rank
two, evaluation along the line through the two basis vectors, `φ ↦ C (φ (b 0)) + C (φ (b 1)) * X`,
vanishes if and only if the element itself is zero. -/
@[blueprint "symmetric_algebra_rank_two_eval_line_eq_zero_iff"]
theorem symmetricAlgebraRankTwoEvalLineEqZeroIff
    {A : Type u} [CommRing A] {W : Type v} [AddCommGroup W] [Module A W]
    (b : Module.Basis (Fin 2) A W) (d : ℕ)
    (G : SymmetricAlgebra A (Module.Dual A W))
    (hG : G ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Module.Dual A W) d) :
    SymmetricAlgebra.lift (R := A)
        ({ toFun := fun φ ↦ Polynomial.C (φ (b 0)) + Polynomial.C (φ (b 1)) * Polynomial.X,
            map_add' := by
              intro φ μ
              simp only [LinearMap.add_apply, map_add]
              ring,
            map_smul' := by
              intro c φ
              simp only [LinearMap.smul_apply, smul_eq_mul, map_mul,
                Polynomial.smul_eq_C_mul, mul_add, mul_assoc, RingHom.id_apply] } :
          Module.Dual A W →ₗ[A] Polynomial A) G = 0 ↔ G = 0 := by
  set ev : Module.Dual A W →ₗ[A] Polynomial A :=
    { toFun := fun φ ↦ Polynomial.C (φ (b 0)) + Polynomial.C (φ (b 1)) * Polynomial.X,
      map_add' := by
        intro φ μ
        simp only [LinearMap.add_apply, map_add]
        ring,
      map_smul' := by
        intro c φ
        simp only [LinearMap.smul_apply, smul_eq_mul, map_mul,
          Polynomial.smul_eq_C_mul, mul_add, mul_assoc, RingHom.id_apply] } with hev
  have hev_apply : ∀ φ : Module.Dual A W,
      ev φ = Polynomial.C (φ (b 0)) + Polynomial.C (φ (b 1)) * Polynomial.X :=
    fun φ ↦ rfl
  set H : MvPolynomial (Fin 2) A :=
    SymmetricAlgebra.equivMvPolynomial b.dualBasis G with hH
  have hHhom : H.IsHomogeneous d :=
    (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff A (Module.Dual A W)
      b.dualBasis d G).mpr hG
  have hcomp : SymmetricAlgebra.lift (R := A) ev =
      (MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X]).comp
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply b.dualBasis.ext
    intro i
    fin_cases i <;>
      simp [hev_apply]
  have heq : SymmetricAlgebra.lift (R := A) ev G =
      MvPolynomial.aeval ![(1 : Polynomial A), Polynomial.X] H := by
    rw [hcomp]
    rfl
  rw [show SymmetricAlgebra.lift (R := A)
        ({ toFun := fun φ ↦ Polynomial.C (φ (b 0)) + Polynomial.C (φ (b 1)) * Polynomial.X,
            map_add' := by
              intro φ μ
              simp only [LinearMap.add_apply, map_add]
              ring,
            map_smul' := by
              intro c φ
              simp only [LinearMap.smul_apply, smul_eq_mul, map_mul,
                Polynomial.smul_eq_C_mul, mul_add, mul_assoc, RingHom.id_apply] } :
          Module.Dual A W →ₗ[A] Polynomial A) G
      = SymmetricAlgebra.lift (R := A) ev G from rfl, heq]
  refine (binaryHomogeneous_aeval_one_X_eq_zero_iff hHhom).trans ?_
  constructor
  · intro hzero
    have : SymmetricAlgebra.equivMvPolynomial b.dualBasis G = 0 := hzero
    exact (map_eq_zero_iff _ (SymmetricAlgebra.equivMvPolynomial b.dualBasis).injective).mp this
  · intro hzero
    rw [hH, hzero]
    simp

end HodgeAtoms
