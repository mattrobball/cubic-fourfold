module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.chartW
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial TensorProduct
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Scaling the argument of a homogeneous polynomial by an element `c` of the target ring
scales the value by `c^n`. -/
theorem aeval_mul_homogeneous {σ : Type*} {n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]
    {F : MvPolynomial σ ℂ} (hF : F.IsHomogeneous n) (c : S) (g : σ → S) :
    MvPolynomial.aeval (fun i => c * g i) F = c ^ n * MvPolynomial.aeval g F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdeg : ∑ i ∈ d.support, d i = n := (hF.degree_eq_sum_deg_support hd).symm
  rw [hdeg]
  ring

/-- The `k`-th binary-form coefficient: the coefficient of `T^k` in
`F(Σᵢ x(1, i, l)·uᵢ + T·Σⱼ x(2, j, l)·vⱼ)`, a polynomial in `T` over `B`. -/
noncomputable abbrev binCoeff (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ) (B : Type) [CommRing B]
    [Algebra ℂ B] (x : ParamIdx a b → B) (u : Fin (a + 1) → B) (v : Fin (b + 1) → B)
    (k : ℕ) : B :=
  (MvPolynomial.aeval (R := ℂ)
      (fun l : Fin 6 => Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
        Polynomial.C (∑ i, x (Sum.inr (i, l)) * v i) * Polynomial.X) F : Polynomial B).coeff k

theorem binCoeff_eq_aeval (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ) (B : Type) [CommRing B]
    [Algebra ℂ B] (x : ParamIdx a b → B) (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) (k : ℕ) :
    binCoeff a b F B x u v k =
      (MvPolynomial.aeval (R := ℂ)
        (fun l : Fin 6 => Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
          Polynomial.C (∑ i, x (Sum.inr (i, l)) * v i) * Polynomial.X) F :
        Polynomial B).coeff k := rfl

/-- Scaling both projective coordinate vectors by `c` scales the `k`-th coefficient by `c^3`. -/
theorem binCoeff_smul_both (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hF : F.IsHomogeneous 3) (B : Type) [CommRing B] [Algebra ℂ B]
    (x : ParamIdx a b → B) (u : Fin (a + 1) → B) (v : Fin (b + 1) → B) (c : B) (k : ℕ) :
    binCoeff a b F B x (fun i => c * u i) (fun j => c * v j) k =
      c ^ 3 * binCoeff a b F B x u v k := by
  unfold binCoeff
  have h1 : ∀ l : Fin 6, (∑ i, x (Sum.inl (i, l)) * (c * u i)) =
      c * ∑ i, x (Sum.inl (i, l)) * u i := by
    intro l; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have h2 : ∀ l : Fin 6, (∑ i, x (Sum.inr (i, l)) * (c * v i)) =
      c * ∑ i, x (Sum.inr (i, l)) * v i := by
    intro l; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hg : (fun l : Fin 6 => Polynomial.C (∑ i, x (Sum.inl (i, l)) * (c * u i)) +
        Polynomial.C (∑ i, x (Sum.inr (i, l)) * (c * v i)) * Polynomial.X) =
      fun l : Fin 6 => Polynomial.C c * (Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
        Polynomial.C (∑ i, x (Sum.inr (i, l)) * v i) * Polynomial.X) := by
    funext l
    rw [h1 l, h2 l, map_mul, map_mul, mul_add]
    ring
  rw [hg, aeval_mul_homogeneous hF (Polynomial.C c)]
  have hc3 : (Polynomial.C c) ^ 3 = Polynomial.C (c ^ 3) := (map_pow (Polynomial.C : B →+* Polynomial B) c 3).symm
  rw [hc3, Polynomial.coeff_C_mul]

/-- Scaling the second coordinate vector by `d` scales the `k`-th coefficient by `d^k`. -/
theorem binCoeff_smul_v (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ) (B : Type) [CommRing B]
    [Algebra ℂ B] (x : ParamIdx a b → B) (u : Fin (a + 1) → B) (v : Fin (b + 1) → B)
    (d : B) (k : ℕ) :
    binCoeff a b F B x u (fun j => d * v j) k = d ^ k * binCoeff a b F B x u v k := by
  unfold binCoeff
  set g : Fin 6 → Polynomial B := fun l => Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
      Polynomial.C (∑ i, x (Sum.inr (i, l)) * v i) * Polynomial.X with hg_def
  set φ : Polynomial B →+* Polynomial B :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.C d * Polynomial.X) with hφ_def
  have hcomp : φ ((aeval (R := ℂ) g) F) = (aeval (R := ℂ) (fun l => φ (g l))) F := by
    have hh : (φ.comp (MvPolynomial.aeval (R := ℂ) g).toRingHom) =
        (MvPolynomial.aeval (R := ℂ) (fun l => φ (g l))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [φ, Polynomial.eval₂RingHom]
      · intro i
        simp
    exact congrArg (fun k => k F) hh
  have hφl : ∀ l : Fin 6, φ (g l) = Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
        Polynomial.C (∑ i, x (Sum.inr (i, l)) * (d * v i)) * Polynomial.X := by
    intro l
    simp only [hg_def, map_add, map_mul, hφ_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    have hsum : (∑ i, x (Sum.inr (i, l)) * (d * v i)) =
        d * ∑ i, x (Sum.inr (i, l)) * v i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum, map_mul]
    ring
  have hg' : (fun l : Fin 6 => Polynomial.C (∑ i, x (Sum.inl (i, l)) * u i) +
        Polynomial.C (∑ i, x (Sum.inr (i, l)) * (d * v i)) * Polynomial.X) =
      fun l => φ (g l) := by
    funext l; rw [hφl l]
  rw [hg', ← hcomp]
  have hφcomp : φ ((aeval (R := ℂ) g) F) =
      ((aeval (R := ℂ) g) F).comp (Polynomial.C d * Polynomial.X) := by
    rw [hφ_def]
    rfl
  rw [hφcomp, Polynomial.comp_C_mul_X_coeff]
  ring

end HodgeAtoms
