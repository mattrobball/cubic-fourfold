module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.coeffs

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- The binary-form coefficients are natural in the coefficient ring along a map of
`ℂ`-algebras. -/
theorem binCoeff_naturality
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ) {B L : Type}
    [CommRing B] [Algebra ℂ B] [CommRing L] [Algebra ℂ L]
    (σ : B →+* L) (hσ : ∀ c : ℂ, σ (algebraMap ℂ B c) = algebraMap ℂ L c)
    (x : ParamIdx a b → B) (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) (k : ℕ) :
    σ (binCoeff a b F B x u v k) =
      binCoeff a b F L (fun ι => σ (x ι)) (fun i => σ (u i)) (fun j => σ (v j)) k := by
  classical
  let gB : Fin 6 → Polynomial B := fun l =>
    Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
      Polynomial.C (∑ i, x (Sum.inr (i, l)) * v i) * Polynomial.X
  let gL : Fin 6 → Polynomial L := fun l =>
    Polynomial.C (∑ i, σ (x (Sum.inl (i, l))) * σ (u i)) +
      Polynomial.C (∑ i, σ (x (Sum.inr (i, l))) * σ (v i)) * Polynomial.X
  have hmap : Polynomial.map σ (MvPolynomial.aeval (R := ℂ) gB F) =
      MvPolynomial.aeval (R := ℂ) gL F := by
    have hring : (Polynomial.mapRingHom σ).comp
          (MvPolynomial.aeval (R := ℂ) gB).toRingHom =
        (MvPolynomial.aeval (R := ℂ) gL).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change (Polynomial.mapRingHom σ) ((MvPolynomial.aeval (R := ℂ) gB) (MvPolynomial.C c)) =
          (MvPolynomial.aeval (R := ℂ) gL) (MvPolynomial.C c)
        rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
        simp [Polynomial.mapRingHom, hσ c]
      · intro i
        change (Polynomial.mapRingHom σ) ((MvPolynomial.aeval (R := ℂ) gB) (MvPolynomial.X i)) =
          (MvPolynomial.aeval (R := ℂ) gL) (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        change Polynomial.map σ (gB i) = gL i
        simp only [gB, gL, Polynomial.mapRingHom, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X]
        congr 1
        · simp only [map_sum, map_mul]
        · congr 1
          simp only [map_sum, map_mul]
    exact RingHom.congr_fun hring F
  rw [binCoeff_eq_aeval (a := a) (b := b) (F := F) (B := B) (x := x) (u := u) (v := v),
    binCoeff_eq_aeval (a := a) (b := b) (F := F) (B := L)
      (x := fun ι => σ (x ι)) (u := fun i => σ (u i)) (v := fun j => σ (v j))]
  change σ ((MvPolynomial.aeval (R := ℂ) gB F).coeff k) =
    (MvPolynomial.aeval (R := ℂ) gL F).coeff k
  have hcoeff := congrArg (fun p : Polynomial L => p.coeff k) hmap
  simpa [Polynomial.coeff_map] using hcoeff

end

end HodgeAtoms
