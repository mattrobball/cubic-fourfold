module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DFinsupp

public noncomputable section

open scoped DirectSum BigOperators

namespace HodgeAtoms

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} [DecidableEq ι] {M : Type w}
  [AddCommGroup M] [Module R M] {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- If a family of maps `q i : N i → M` has left inverses `p i` that kill every other
summand (`p i ∘ q j = 0` for `i ≠ j`) and the sum of `q i ∘ p i` is the identity on `M`
over a finite set `S`, with the other summands subsingletons, then the direct sum map
`⨁ i, N i → M` is bijective. -/
theorem bijective_directSum_toModule_of_finite_support
    (S : Finset ι) (q : ∀ i, N i →ₗ[R] M) (p : ∀ i, M →ₗ[R] N i)
    (hqp : ∀ i ∈ S, (p i).comp (q i) = LinearMap.id)
    (hpq : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (p i).comp (q j) = 0)
    (hN : ∀ i ∉ S, Subsingleton (N i))
    (hsplit : ∀ x : M, ∑ i ∈ S, q i (p i x) = x) :
    Function.Bijective (DirectSum.toModule R ι M q) := by
  classical
  have hto : ∀ (j : ι) (a : N j),
      (DirectSum.toModule R ι M q) (DFinsupp.single j a) = q j a := fun j a =>
    DFinsupp.lsum_single (S := ℕ) q j a
  have hproj : ∀ i ∈ S,
      (p i).comp (DirectSum.toModule R ι M q) = (DFinsupp.lapply (M := N) i) := by
    intro i hi
    refine DFinsupp.lhom_ext (fun j a => ?_)
    rw [LinearMap.comp_apply, hto, DFinsupp.lapply_apply]
    by_cases hj : j ∈ S
    · by_cases hij : i = j
      · subst hij
        have h1 : p i (q i a) = a := congrArg (fun f => f a) (hqp i hi)
        rw [h1]
        exact (DFinsupp.single_eq_same).symm
      · have h0 : p i (q j a) = 0 := congrArg (fun f => f a) (hpq i hi j hj hij)
        rw [h0]
        exact (DFinsupp.single_eq_of_ne (i := j) (i' := i) (b := a) hij).symm
    · have ha : a = 0 := (hN j hj).allEq a 0
      rw [ha]
      simp
  constructor
  · intro x y hxy
    apply DFinsupp.ext
    intro i
    by_cases hi : i ∈ S
    · have hx : p i ((DirectSum.toModule R ι M q) x) = x i :=
        LinearMap.congr_fun (hproj i hi) x
      have hy : p i ((DirectSum.toModule R ι M q) y) = y i :=
        LinearMap.congr_fun (hproj i hi) y
      rw [← hx, ← hy, hxy]
    · exact (hN i hi).allEq (x i) (y i)
  · intro x
    refine ⟨∑ i ∈ S, DirectSum.lof R ι N i (p i x), ?_⟩
    simp only [map_sum, DirectSum.toModule_lof]
    exact hsplit x

end HodgeAtoms
