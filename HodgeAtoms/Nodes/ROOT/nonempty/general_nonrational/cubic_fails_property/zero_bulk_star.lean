module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.zero_bulk_charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

open Polynomial

namespace HodgeAtoms

/-- Let `π : R → S` be a homomorphism of commutative rings, `N` a `5 × 5` matrix over `R` whose
image over `S` is three times the zero-bulk matrix with parameters `α, β`, and `N'` a square
matrix over `R` of size one whose image over `S` is zero. If the characteristic polynomial `g`
of `N'` divides `(f'') ^ (deg g)`, where `f` is the characteristic polynomial of `N`, then
`54 * (2 * α + β) = 0` in `S`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.zero_bulk_star"]
theorem zero_bulk_star {R S : Type} [CommRing R] [CommRing S] (π : R →+* S)
    {J : Type} [Fintype J] [DecidableEq J] (hJ : Fintype.card J = 1)
    (N : Matrix (Fin 5) (Fin 5) R) (N' : Matrix J J R) (α β : S)
    (hN : N.map π = 3 • !![0, 0, α, 0, 0;
                           1, 0, 0, β, 0;
                           0, 1, 0, 0, α;
                           0, 0, 1, 0, 0;
                           0, 0, 0, 1, 0])
    (hN' : N'.map π = 0)
    (hdvd : N'.charpoly ∣ (derivative (derivative N.charpoly)) ^ N'.charpoly.natDegree) :
    54 * (2 * α + β) = 0 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have h01 : (0 : S) = 1 := by
      rw [← map_zero π, ← map_one π]
      exact congrArg π (Subsingleton.elim _ _)
    have : Subsingleton S := subsingleton_iff_zero_eq_one.mp h01
    exact Subsingleton.elim _ _
  have hdeg : N'.charpoly.natDegree = 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, hJ]
  rw [hdeg, pow_one] at hdvd
  have hg : N'.charpoly.map π = X := by
    rw [← Matrix.charpoly_map, hN', Matrix.charpoly_zero, hJ, pow_one]
  have hf : N.charpoly.map π = X ^ 5 - C (27 * (2 * α + β)) * X ^ 2 := by
    rw [← Matrix.charpoly_map, hN]
    exact (zero_bulk_charpoly.1 α β).1
  have hmap := Polynomial.map_dvd π hdvd
  rw [hg, ← Polynomial.derivative_map, ← Polynomial.derivative_map, hf] at hmap
  have h0 := Polynomial.X_dvd_iff.mp hmap
  simp only [derivative_sub, derivative_X_pow, derivative_C_mul_X_pow] at h0
  simp at h0
  linear_combination h0
end HodgeAtoms
