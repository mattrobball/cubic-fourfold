module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_induction
public section
open scoped TensorProduct
open Ideal.AssociatedGraded
namespace HodgeAtoms

variable {k A B T : Type} [Field k] [CommRing A] [CommRing B] [CommRing T]
  [Algebra k A] [Algebra k B] [Algebra k T]

/-- A pair of points of the two affine normal cones gives a point of
the normal cone of the product, with the prescribed two restrictions. -/
theorem bigJFixed_graded_product
    (I : Ideal A) (J : Ideal B)
    (L : Ideal (A ⊗[k] B))
    (eq : L = I.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom ⊔
      J.map (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom)
    (f : I.AssociatedGraded →+* T) (g : J.AssociatedGraded →+* T)
    (hf : ∀ a : k, f (algebraMap A _ (algebraMap k A a)) = algebraMap k T a)
    (hg : ∀ b : k, g (algebraMap B _ (algebraMap k B b)) = algebraMap k T b)
    (hi : I ≤ L.comap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom)
    (hj : J ≤ L.comap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom) :
    ∃ φ : L.AssociatedGraded →+* T, φ.comp (Ideal.AssociatedGraded.map _ hi) = f ∧
      φ.comp (Ideal.AssociatedGraded.map _ hj) = g := by
  obtain ⟨F,hF⟩ := bigJFixed_graded_pair I J f g hf hg
  have ho : F 0 1 = 1 := by
    simpa only [Nat.zero_add, Algebra.TensorProduct.one_def, mk_zero_one, map_one, mul_one]
      using (hF 0 0 ⟨1,I.mem_pow_zero _⟩ ⟨1,J.mem_pow_zero _⟩).1
  have hz : ∀ n, ∀ x ∈ L^(n+1), F n x = 0 := by
    intro n
    refine bigJFixed_graded_induction I J L eq (n+1) (fun x => F n x = 0) (map_zero _) ?_ ?_
    · intro x y hx hy
      rw [map_add,hx,hy,add_zero]
    · intro i j h x y
      exact (hF i j x y).2 n (by omega)
  have hm : ∀ i j, ∀ x ∈ L^i, ∀ y ∈ L^j, F (i+j) (x*y) = F i x * F j y := by
    intro i j
    refine bigJFixed_graded_induction I J L eq i
      (fun x => ∀ y ∈ L^j, F (i+j) (x*y) = F i x * F j y) ?_ ?_ ?_
    · simp
    · intro x y hx hy z hz'
      rw [add_mul, map_add, hx z hz', hy z hz', map_add, add_mul]
    intro a b hab x y
    subst i
    refine bigJFixed_graded_induction I J L eq j
      (fun z => F (a+b+j) (x.val ⊗ₜ[k] y.val * z) = F (a+b) (x.val ⊗ₜ[k] y.val) * F j z) ?_ ?_ ?_
    · simp
    · intro u v hu hv
      rw [mul_add, map_add, hu, hv, map_add, mul_add]
    intro c d hcd u v
    subst j
    rw [Algebra.TensorProduct.tmul_mul_tmul, (hF a b x y).1, (hF c d u v).1,
      show a+b+(c+d) = a+c+(b+d) by omega,
      (hF (a+c) (b+d) ⟨x.val*u.val, Ideal.mul_mem_pow_add x.property u.property⟩
        ⟨y.val*v.val, Ideal.mul_mem_pow_add y.property v.property⟩).1,
      ← mk_mul_mk, ← mk_mul_mk, map_mul, map_mul]
    ring
  obtain ⟨φ,hφ⟩ := bigJFixed_graded_extend L F ho hz hm
  refine ⟨φ, Ideal.AssociatedGraded.ringHom_ext ?_, Ideal.AssociatedGraded.ringHom_ext ?_⟩
  · intro n x
    rw [RingHom.comp_apply, map_mk, hφ]
    change F n (x.val ⊗ₜ[k] 1) = _
    simpa only [Nat.add_zero, mk_zero_one, map_one, mul_one] using
      (hF n 0 x ⟨1,J.mem_pow_zero _⟩).1
  · intro n y
    rw [RingHom.comp_apply, map_mk, hφ]
    change F n (1 ⊗ₜ[k] y.val) = _
    simpa only [Nat.zero_add, mk_zero_one, map_one, one_mul] using
      (hF 0 n ⟨1,I.mem_pow_zero _⟩ y).1

end HodgeAtoms
