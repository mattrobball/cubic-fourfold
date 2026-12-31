module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Node.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence

public section

open MvPolynomial TauCeti

namespace HodgeAtoms

universe u

/-- **L2 of the local uniqueness route.** Let `A` be a commutative ring with elements `a, b`, and
let `R = A[x, y]/(xy − ab)` with coordinates `x = coord 0`, `y = coord 1`; let `I = (x − a, y − b)`
be the ideal of the section `(a, b)` of the nodal family. Then every `R`-linear map `I ⟶ R` is an
`R`-linear combination of the inclusion `I ⊆ R` and the map `h₀ : x − a ↦ x, y − b ↦ −b`: for
`u, v ∈ R` satisfying the relations `y u + a v = 0` and `b u + x v = 0` of a map on the generators
of `I`, there are `c, d ∈ R` with `u = c (x − a) + d x` and `v = c (y − b) − d b`. -/
theorem nodeHomSectionIdeal {A : Type u} [CommRing A] (a b : A) :
    ∀ u v : NodeAlgebra A (a * b),
      NodeAlgebra.coord (a * b) 1 * u + algebraMap A (NodeAlgebra A (a * b)) a * v = 0 →
      algebraMap A (NodeAlgebra A (a * b)) b * u + NodeAlgebra.coord (a * b) 0 * v = 0 →
      ∃ c d : NodeAlgebra A (a * b),
        u = c * (NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a) +
          d * NodeAlgebra.coord (a * b) 0 ∧
        v = c * (NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b) -
          d * algebraMap A (NodeAlgebra A (a * b)) b := by
  intro u v hu hv
  set P := MvPolynomial (Fin 2) A with hPdef
  set f : P := X 0 * X 1 - C (a * b) with hfdef
  have hfmem : f ∈ nonZeroDivisors P := by
    have h := MvPolynomial.prod_X_sub_C_mem_nonZeroDivisors (σ := Fin 2) (R := A) (a * b)
    simpa [f, Fin.prod_univ_two] using h
  have hfreg : ∀ x : P, f * x = 0 → x = 0 :=
    fun x hx => (mem_nonZeroDivisors_iff.mp hfmem).1 x hx
  have hCmul : ∀ x y : A, (C (x * y) : P) = C x * C y := fun x y => map_mul C x y
  obtain ⟨U, rfl⟩ := NodeAlgebra.mk_surjective (R := A) (a := a * b) u
  obtain ⟨V, rfl⟩ := NodeAlgebra.mk_surjective (R := A) (a := a * b) v
  have hmkC : ∀ x : A, NodeAlgebra.mk (a * b) (C x) =
      algebraMap A (NodeAlgebra A (a * b)) x := by
    intro x
    exact (NodeAlgebra.mk (a * b)).commutes x
  have h1 : NodeAlgebra.mk (a * b) (X 1 * U + C a * V) = 0 := by
    simp only [map_add, map_mul, NodeAlgebra.mk_X, hmkC]
    exact hu
  have h2 : NodeAlgebra.mk (a * b) (C b * U + X 0 * V) = 0 := by
    simp only [map_add, map_mul, NodeAlgebra.mk_X, hmkC]
    exact hv
  have hker1 : X 1 * U + C a * V ∈ Ideal.span {f} := by
    rw [← NodeAlgebra.ker_mk (a := a * b)]
    exact (RingHom.mem_ker).mpr h1
  have hker2 : C b * U + X 0 * V ∈ Ideal.span {f} := by
    rw [← NodeAlgebra.ker_mk (a := a * b)]
    exact (RingHom.mem_ker).mpr h2
  obtain ⟨W1, hW1⟩ := Ideal.mem_span_singleton.mp hker1
  obtain ⟨W2, hW2⟩ := Ideal.mem_span_singleton.mp hker2
  have hU : U = X 0 * W1 - C a * W2 := by
    have e : f * (X 0 * W1 - C a * W2) = f * U := by
      have step1 : f * (X 0 * W1 - C a * W2) = X 0 * (f * W1) - C a * (f * W2) := by ring
      rw [step1, ← hW1, ← hW2, hfdef, hCmul a b]
      ring
    have h0 : f * (U - (X 0 * W1 - C a * W2)) = 0 := by
      rw [mul_sub, e, sub_self]
    exact sub_eq_zero.mp (hfreg _ h0)
  have hV : V = -C b * W1 + X 1 * W2 := by
    have e : f * (-C b * W1 + X 1 * W2) = f * V := by
      have step1 : f * (-C b * W1 + X 1 * W2) = -(C b) * (f * W1) + X 1 * (f * W2) := by
        ring
      rw [step1, ← hW1, ← hW2, hfdef, hCmul a b]
      ring
    have h0 : f * (V - (-C b * W1 + X 1 * W2)) = 0 := by
      rw [mul_sub, e, sub_self]
    exact sub_eq_zero.mp (hfreg _ h0)
  refine ⟨NodeAlgebra.mk (a * b) W2, NodeAlgebra.mk (a * b) W1 - NodeAlgebra.mk (a * b) W2,
    ?_, ?_⟩
  · rw [hU]
    simp only [map_sub, map_mul, NodeAlgebra.mk_X, hmkC]
    ring
  · rw [hV]
    simp only [map_add, map_neg, map_mul, NodeAlgebra.mk_X, hmkC]
    ring

end HodgeAtoms
