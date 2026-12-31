module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Semilinear

public section

namespace HodgeAtoms

universe u

/-- Evaluating the restriction of a symmetric-algebra element along the line `X + T • Y`
in `W` gives the multivariate-polynomial evaluation of its coordinate polynomial at
`x + T y`. -/
@[blueprint "symmetric_algebra_restriction_eval_line"]
theorem symmetricAlgebraRestrictionEvalLine
    {𝕜 : Type u} [CommRing 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι 𝕜 V)
    (F : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V))
    {A : Type u} [CommRing A] [Algebra 𝕜 A]
    {W : Type u} [AddCommGroup W] [Module A W]
    (L : Module.Dual 𝕜 V →ₗ[𝕜] Module.Dual A W)
    (X Y : W) (x y : ι → A)
    (hX : ∀ i, L (b.dualBasis i) X = x i)
    (hY : ∀ i, L (b.dualBasis i) Y = y i) :
    SymmetricAlgebra.lift (R := A)
        ({ toFun := fun φ ↦ Polynomial.C (φ X) + Polynomial.C (φ Y) * Polynomial.X,
            map_add' := by
              intro φ μ
              simp only [LinearMap.add_apply, map_add]
              ring,
            map_smul' := by
              intro c φ
              simp only [LinearMap.smul_apply, smul_eq_mul, map_mul,
                Polynomial.smul_eq_C_mul, mul_add, mul_assoc, RingHom.id_apply] } :
          Module.Dual A W →ₗ[A] Polynomial A)
        (SymmetricAlgebra.lift (R := 𝕜)
          ((SymmetricAlgebra.ι A (Module.Dual A W)).restrictScalars 𝕜 ∘ₗ L) F)
      = MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap 𝕜 A))
          (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)
          (SymmetricAlgebra.equivMvPolynomial b.dualBasis F) := by
  set ev : Module.Dual A W →ₗ[A] Polynomial A :=
    { toFun := fun φ ↦ Polynomial.C (φ X) + Polynomial.C (φ Y) * Polynomial.X,
      map_add' := by
        intro φ μ
        simp only [LinearMap.add_apply, map_add]
        ring,
      map_smul' := by
        intro c φ
        simp only [LinearMap.smul_apply, smul_eq_mul, map_mul,
          Polynomial.smul_eq_C_mul, mul_add, mul_assoc, RingHom.id_apply] } with hev
  have hev_apply : ∀ φ : Module.Dual A W,
      ev φ = Polynomial.C (φ X) + Polynomial.C (φ Y) * Polynomial.X :=
    fun φ ↦ rfl
  set restr : SymmetricAlgebra 𝕜 (Module.Dual 𝕜 V) →ₐ[𝕜]
      SymmetricAlgebra A (Module.Dual A W) :=
    SymmetricAlgebra.lift (R := 𝕜)
      ((SymmetricAlgebra.ι A (Module.Dual A W)).restrictScalars 𝕜 ∘ₗ L) with hrestr
  have hcomp : ((SymmetricAlgebra.lift (R := A) ev).restrictScalars 𝕜).comp restr
      = (MvPolynomial.aeval
          (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)).comp
          (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply b.dualBasis.ext
    intro i
    show (((SymmetricAlgebra.lift (R := A) ev).restrictScalars 𝕜).comp restr)
        ((SymmetricAlgebra.ι 𝕜 (Module.Dual 𝕜 V)) (b.dualBasis i))
      = ((MvPolynomial.aeval
          (fun i ↦ Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)).comp
          (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toAlgHom)
        ((SymmetricAlgebra.ι 𝕜 (Module.Dual 𝕜 V)) (b.dualBasis i))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      hrestr, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply,
      AlgEquiv.coe_toAlgHom, SymmetricAlgebra.equivMvPolynomial_ι_apply,
      MvPolynomial.aeval_X, hev_apply, hX i, hY i]
  have happ := DFunLike.congr_fun hcomp F
  have hmap : algebraMap 𝕜 (Polynomial A) = Polynomial.C.comp (algebraMap 𝕜 A) :=
    RingHom.ext fun r ↦ by simp [Polynomial.algebraMap_apply]
  simpa [hev, hrestr, MvPolynomial.aeval_def, hmap] using happ

end HodgeAtoms
