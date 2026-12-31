module

public import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.fittingIdeal_stacks_eq_tauCeti
import TauCeti.RingTheory.FittingIdeal.Determinant
import Mathlib.Algebra.Module.Projective

public section

namespace HodgeAtoms

/-- The first Fitting ideal of a finite module annihilates the kernel
of any surjection onto a free module of rank one. -/
theorem qrrCoverResidue_module {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (hn : Module.finrank R N = 1) :
    Stacks.fittingIdeal (R := R) (M := M) 1 ≤ Module.annihilator R (LinearMap.ker f) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  have h (n : N) : f (s n) = n := LinearMap.congr_fun hs n
  let p : M →ₗ[R] LinearMap.ker f :=
    (LinearMap.id - s.comp f).codRestrict (LinearMap.ker f) fun x => by
      change f (x - s (f x)) = 0
      rw [map_sub, h, sub_self]
  have hp (z : LinearMap.ker f) : p z = z := by
    apply Subtype.ext
    change z.val - s (f z.val) = z.val
    rw [LinearMap.mem_ker.mp z.property, map_zero, sub_zero]
  have hps (n : N) : p (s n) = 0 := by
    apply Subtype.ext
    change s n - s (f (s n)) = 0
    rw [h, sub_self]
  have : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_surjective p (fun z => ⟨z, hp z⟩)
  have hsurj : Function.Surjective (p.prod f) := by
    rintro ⟨z,n⟩
    refine ⟨z.val + s n, Prod.ext ?_ ?_⟩
    · change p (z.val + s n) = z
      rw [map_add, hp, hps, add_zero]
    · change f (z.val + s n) = n
      rw [map_add, LinearMap.mem_ker.mp z.property, h, zero_add]
  have eq := TauCeti.fittingIdeal_prod_add_finrank R (LinearMap.ker f) N 0
  rw [hn, zero_add] at eq
  have le := TauCeti.fittingIdeal_le_of_surjective hsurj 1
  rw [eq] at le
  exact (Stack.fittingIdeal_stacks_eq_tauCeti (R := R) (M := M) 1).le.trans
    (le.trans TauCeti.fittingIdeal_zero_le_annihilator)

end HodgeAtoms
