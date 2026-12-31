module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Support
import Mathlib.LinearAlgebra.Dual.Lemmas

public section

set_option autoImplicit false

open TensorProduct

namespace HodgeAtoms.Stack

/-- Let `φ : R → S` be a map of commutative rings, `M` a finite `R`-module and `q` a prime of `S`. If every additive
map from `M` to the residue field of `q` which is linear along `φ` vanishes, then some element of `R` whose image is
not in `q` kills `M`. -/
theorem exists_annihilator_not_mem {R S M : Type*} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (φ : R →+* S) (q : Ideal S) [q.IsPrime]
    (h : ∀ g : M → q.ResidueField, (∀ x y, g (x + y) = g x + g y) →
      (∀ (r : R) (x : M), g (r • x) = algebraMap S q.ResidueField (φ r) * g x) → ∀ x, g x = 0) :
    ∃ r : R, φ r ∉ q ∧ ∀ m : M, r • m = 0 := by
  by_contra hc
  push Not at hc
  let p : PrimeSpectrum R := ⟨q.comap φ, inferInstance⟩
  have hle : Module.annihilator R M ≤ p.asIdeal := by
    intro r hr
    by_contra hrq
    obtain ⟨m, hm⟩ := hc r hrq
    exact hm (Module.mem_annihilator.1 hr m)
  have hs : p ∈ Module.support R M := Module.mem_support_iff_of_finite.2 hle
  have hn : Nontrivial (p.asIdeal.ResidueField ⊗[R] M) :=
    (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).1 hs
  obtain ⟨z, hz⟩ := exists_ne (0 : p.asIdeal.ResidueField ⊗[R] M)
  apply hz
  refine (Module.forall_dual_apply_eq_zero_iff p.asIdeal.ResidueField z).1 fun l => ?_
  let e : p.asIdeal.ResidueField →+* q.ResidueField := Ideal.ResidueField.map p.asIdeal q φ rfl
  have he : ∀ r : R, e (algebraMap R p.asIdeal.ResidueField r) = algebraMap S q.ResidueField (φ r) := fun r =>
    IsLocalRing.ResidueField.map_residue _ _ |>.trans (congrArg _ (Localization.localRingHom_to_map _ _ _ _ _))
  have hl : ∀ m : M, l (1 ⊗ₜ[R] m) = 0 := by
    intro m
    apply e.injective
    rw [map_zero]
    refine h (fun m => e (l (1 ⊗ₜ[R] m))) (fun x y => ?_) (fun r x => ?_) m
    · rw [TensorProduct.tmul_add, map_add, map_add]
    · have h1 : (1 : p.asIdeal.ResidueField) ⊗ₜ[R] (r • x) =
          (algebraMap R p.asIdeal.ResidueField r) • ((1 : p.asIdeal.ResidueField) ⊗ₜ[R] x) := by
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      change e (l (1 ⊗ₜ[R] (r • x))) = _
      rw [h1, map_smul, smul_eq_mul, map_mul, he]
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero l
  | tmul a m =>
    have h1 : a ⊗ₜ[R] m = a • ((1 : p.asIdeal.ResidueField) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, hl, smul_zero]
  | add x y hx hy =>
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0; simp
      · rw [zero_add]; exact hy hy0
    · by_cases hy0 : y = 0
      · subst hy0; rw [add_zero]; exact hx hx0
      · rw [map_add, hx hx0, hy hy0, add_zero]

end HodgeAtoms.Stack
