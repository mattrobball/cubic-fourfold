module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic

public section

open CategoryTheory

namespace HodgeAtoms

/-- Over a commutative complex algebra `D`, the coordinates of the lift of a symmetric
algebra element in the monomial coordinates of the target symmetric power are the
evaluation of its coordinates: the polynomial formed from the coordinates of the lift
of each dual basis vector is substituted into the polynomial coefficients of the
element. -/
@[blueprint "symmetric_algebra_lift_coordinates_base"]
theorem symmetric_algebra_lift_coordinates_base
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis (Fin 6) ℂ V)
    {D : Type*} [CommRing D] [Algebra ℂ D]
    {W : Type*} [AddCommGroup W] [Module D W]
    (w : Module.Basis (Fin 2) D W)
    (L : Module.Dual ℂ V →ₗ[ℂ] Module.Dual D W)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V)) :
    SymmetricAlgebra.equivMvPolynomial w.dualBasis
        (SymmetricAlgebra.lift (R := ℂ)
          ((SymmetricAlgebra.ι D (Module.Dual D W)).restrictScalars ℂ ∘ₗ L) F) =
      MvPolynomial.aeval
        (fun k => SymmetricAlgebra.equivMvPolynomial w.dualBasis
          (SymmetricAlgebra.ι D (Module.Dual D W) (L (b.dualBasis k))))
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis F) := by
  classical
  let A := SymmetricAlgebra ℂ (Module.Dual ℂ V)
  let fL : Module.Dual ℂ V →ₗ[ℂ] SymmetricAlgebra D (Module.Dual D W) :=
    (SymmetricAlgebra.ι D (Module.Dual D W)).restrictScalars ℂ ∘ₗ L
  let v : Fin 6 → MvPolynomial (Fin 2) D := fun k =>
    SymmetricAlgebra.equivMvPolynomial w.dualBasis
      (SymmetricAlgebra.ι D (Module.Dual D W) (L (b.dualBasis k)))
  let lhs : A →+* MvPolynomial (Fin 2) D :=
    (SymmetricAlgebra.equivMvPolynomial w.dualBasis).toRingHom.comp
      (SymmetricAlgebra.lift (R := ℂ) fL).toRingHom
  let rhs : A →+* MvPolynomial (Fin 2) D :=
    (MvPolynomial.aeval v).toRingHom.comp
      (SymmetricAlgebra.equivMvPolynomial b.dualBasis).toRingHom
  have hlhs_const (c : ℂ) :
      lhs (algebraMap ℂ A c) = MvPolynomial.C (algebraMap ℂ D c) := by
    have h1 : (SymmetricAlgebra.lift (R := ℂ) fL) (algebraMap ℂ A c) =
        algebraMap ℂ (SymmetricAlgebra D (Module.Dual D W)) c :=
      (SymmetricAlgebra.lift (R := ℂ) fL).commutes c
    change SymmetricAlgebra.equivMvPolynomial w.dualBasis
        ((SymmetricAlgebra.lift (R := ℂ) fL) (algebraMap ℂ A c)) = _
    rw [h1]
    rw [IsScalarTower.algebraMap_apply ℂ D (SymmetricAlgebra D (Module.Dual D W)) c]
    rw [AlgEquiv.commutes (SymmetricAlgebra.equivMvPolynomial w.dualBasis) (algebraMap ℂ D c)]
    rfl
  have hrhs_const (c : ℂ) :
      rhs (algebraMap ℂ A c) = MvPolynomial.C (algebraMap ℂ D c) := by
    change MvPolynomial.aeval v
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis (algebraMap ℂ A c)) = _
    rw [AlgEquiv.commutes (SymmetricAlgebra.equivMvPolynomial b.dualBasis) c]
    simp [MvPolynomial.algebraMap_eq]
  have hmul_lhs (c : ℂ) (x : A) :
      lhs (algebraMap ℂ A c * x) =
        (MvPolynomial.C (algebraMap ℂ D c)) * lhs x := by
    rw [map_mul, hlhs_const]
  have hmul_rhs (c : ℂ) (x : A) :
      rhs (algebraMap ℂ A c * x) =
        (MvPolynomial.C (algebraMap ℂ D c)) * rhs x := by
    rw [map_mul, hrhs_const]
  have hgen (k : Fin 6) :
      lhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (b.dualBasis k)) =
        rhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (b.dualBasis k)) := by
    change SymmetricAlgebra.equivMvPolynomial w.dualBasis
        (SymmetricAlgebra.lift (R := ℂ) fL
          (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (b.dualBasis k))) =
      MvPolynomial.aeval v
        (SymmetricAlgebra.equivMvPolynomial b.dualBasis
          (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (b.dualBasis k)))
    rw [SymmetricAlgebra.lift_ι_apply]
    have hx : SymmetricAlgebra.equivMvPolynomial b.dualBasis
        (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (b.dualBasis k)) =
        (MvPolynomial.X k : MvPolynomial (Fin 6) ℂ) := by
      simpa using (SymmetricAlgebra.equivMvPolynomial_ι_apply b.dualBasis k)
    rw [hx, MvPolynomial.aeval_X]
    change SymmetricAlgebra.equivMvPolynomial w.dualBasis
        ((SymmetricAlgebra.ι D (Module.Dual D W)).restrictScalars ℂ (L (b.dualBasis k))) =
      v k
    rfl
  let phiL : Module.Dual ℂ V →ₗ[ℂ] MvPolynomial (Fin 2) D :=
    { toFun := fun m => lhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m)
      map_add' := by
        intro m n
        change lhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (m + n)) = _
        rw [map_add, map_add]
      map_smul' := by
        intro c m
        change lhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (c • m)) =
          c • lhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m)
        rw [map_smul]
        change lhs (c • SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m) = _
        rw [Algebra.smul_def]
        change lhs (algebraMap ℂ A c * SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m) = _
        rw [hmul_lhs]
        rw [Algebra.smul_def]
        simp [MvPolynomial.algebraMap_eq] }
  let phiR : Module.Dual ℂ V →ₗ[ℂ] MvPolynomial (Fin 2) D :=
    { toFun := fun m => rhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m)
      map_add' := by
        intro m n
        change rhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (m + n)) = _
        rw [map_add, map_add]
      map_smul' := by
        intro c m
        change rhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) (c • m)) =
          c • rhs (SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m)
        rw [map_smul]
        change rhs (c • SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m) = _
        rw [Algebra.smul_def]
        change rhs (algebraMap ℂ A c * SymmetricAlgebra.ι ℂ (Module.Dual ℂ V) m) = _
        rw [hmul_rhs]
        rw [Algebra.smul_def]
        simp [MvPolynomial.algebraMap_eq] }
  have hphi : phiL = phiR := by
    apply b.dualBasis.ext
    intro k
    exact hgen k
  have key : lhs = rhs := by
    apply SymmetricAlgebra.ringHom_ext
    · apply RingHom.ext
      intro c
      simp only [RingHom.comp_apply]
      change lhs (algebraMap ℂ A c) = rhs (algebraMap ℂ A c)
      rw [hlhs_const, hrhs_const]
    · intro m
      exact congrArg (fun φ : Module.Dual ℂ V →ₗ[ℂ] MvPolynomial (Fin 2) D => φ m) hphi
  exact congrFun (congrArg DFunLike.coe key) F

end HodgeAtoms
