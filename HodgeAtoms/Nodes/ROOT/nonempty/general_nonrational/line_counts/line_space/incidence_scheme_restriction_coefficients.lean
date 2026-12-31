module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.MvPolynomial.LineRestriction
public import Mathlib.CategoryTheory.Countable
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

public section

open Polynomial

namespace HodgeAtoms

/-- For a homogeneous cubic in six variables, the restriction to `x + T y` vanishes exactly
when all four of its coefficients vanish after evaluating the coordinate variables at `x` and
`y`. -/
@[blueprint "incidence_scheme_restriction_coefficients"]
theorem incidenceScheme_restrictionCoefficients
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (b : Module.Basis (Fin 6) ℂ V)
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F) :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A),
      let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun j =>
        (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
          (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
            Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
          Fpoly).coeff j
      (MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℂ A))
        (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly = 0) ↔
        ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0 := by
  intro A _ _ x y
  let p : Polynomial A := MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℂ A))
    (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly
  let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun j =>
    (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
      (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
        Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
      Fpoly).coeff j
  let q : Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :=
    MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
      (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
        Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
      Fpoly
  let f : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ →+* A :=
    (MvPolynomial.aeval (Sum.elim x y) :
      MvPolynomial (Fin 6 ⊕ Fin 6) ℂ →ₐ[ℂ] A).toRingHom
  have hcomp : (Polynomial.mapRingHom f).comp (Polynomial.C.comp MvPolynomial.C) =
      Polynomial.C.comp (algebraMap ℂ A) := by
    ext c
    simp [f]
  have hvars : (fun i => (Polynomial.mapRingHom f)
        (Polynomial.C (MvPolynomial.X (Sum.inl i)) +
          Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)) =
      (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) := by
    funext i
    simp [f]
  have hp : p = q.map f := by
    have heval := MvPolynomial.hom_eval₂ (p := Fpoly)
        (f := Polynomial.C.comp MvPolynomial.C)
        (φ := Polynomial.mapRingHom f)
        (g := fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
          Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
    rw [hcomp, hvars] at heval
    exact heval.symm
  have hcoeff (j : Fin 4) : p.coeff j = MvPolynomial.aeval (Sum.elim x y) (coeff j) := by
    rw [hp, Polynomial.coeff_map]
    rfl
  have hhom : MvPolynomial.IsHomogeneous Fpoly 3 := by
    rw [hFpoly]
    exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ
      (Module.Dual ℂ V) b.dualBasis 3 F).2 hF
  have hdegree : p.natDegree ≤ 3 := by
    calc
      p.natDegree ≤ Fpoly.totalDegree := by
        simpa [p, MvPolynomial.eval₂] using
          (MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le Fpoly (algebraMap ℂ A) x y)
      _ ≤ 3 := hhom.totalDegree_le
  constructor
  · intro hp j
    have hp' : p = 0 := by simpa [p] using hp
    rw [← hcoeff j]
    rw [hp']
    simp
  · intro h
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < 4
    · calc
        p.coeff n = MvPolynomial.aeval (Sum.elim x y) (coeff ⟨n, hn⟩) := hcoeff ⟨n, hn⟩
        _ = 0 := h ⟨n, hn⟩
    · have hlt : p.natDegree < n := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

end HodgeAtoms
