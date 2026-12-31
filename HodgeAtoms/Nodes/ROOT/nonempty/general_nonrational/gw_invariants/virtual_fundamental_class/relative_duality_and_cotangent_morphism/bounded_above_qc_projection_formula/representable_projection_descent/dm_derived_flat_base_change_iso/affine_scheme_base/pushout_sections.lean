module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.module_sections
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Base change of modules along a pushout of rings, for modules over larger rings
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- A comparison of modules over a pushout square of rings is bijective when both upper modules
have the universal property of extension of scalars. The modules are given over larger rings, and
the scalars of the square act through ring maps to these. -/
theorem bijective_of_pushout_sections
    {R A C D : Type u} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
    (a : R →+* A) (c : R →+* C) (b : A →+* D) (d : C →+* D)
    (hpush : IsPushout (CommRingCat.ofHom c) (CommRingCat.ofHom a) (CommRingCat.ofHom d)
      (CommRingCat.ofHom b))
    {OS OA OC OD : Type (u + 1)} [Ring OS] [Ring OA] [Ring OC] [Ring OD]
    (χS : R →+* OS) (χA : A →+* OA) (χC : C →+* OC) (χD : D →+* OD)
    {σS : R → OS} {σA : A → OA} {σC : C → OC} {σD : D → OD}
    (eS : ∀ r, χS r = σS r) (eA : ∀ r, χA r = σA r) (eC : ∀ r, χC r = σC r)
    (eD : ∀ r, χD r = σD r)
    {N N' M P Q : Type (u + 1)} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup M]
    [AddCommGroup P] [AddCommGroup Q] [Module OS N] [Module OA N'] [Module OC M] [Module OD P]
    [Module OA Q] (φ₁ : N → N') (φ₂ : M → P)
    (E₁ : ∀ [Module R N] [Module A N'], (∀ (r : R) (n : N), r • n = σS r • n) →
      (∀ (r : A) (n : N'), r • n = σA r • n) →
      (∀ x y, φ₁ (x + y) = φ₁ x + φ₁ y) ∧ (∀ (r : R) n, φ₁ (r • n) = a r • φ₁ n) ∧
      ∀ (T : Type (u + 1)) [AddCommGroup T] [Module A T] (g : N → T),
        (∀ x y, g (x + y) = g x + g y) → (∀ (r : R) n, g (r • n) = a r • g n) →
        ∃! g' : N' → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
          (∀ (r : A) z, g' (r • z) = r • g' z) ∧ ∀ n, g' (φ₁ n) = g n)
    (E₂ : ∀ [Module C M] [Module D P], (∀ (r : C) (n : M), r • n = σC r • n) →
      (∀ (r : D) (n : P), r • n = σD r • n) →
      (∀ x y, φ₂ (x + y) = φ₂ x + φ₂ y) ∧ (∀ (r : C) n, φ₂ (r • n) = d r • φ₂ n) ∧
      ∀ (T : Type (u + 1)) [AddCommGroup T] [Module D T] (g : M → T),
        (∀ x y, g (x + y) = g x + g y) → (∀ (r : C) n, g (r • n) = d r • g n) →
        ∃! g' : P → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
          (∀ (r : D) z, g' (r • z) = r • g' z) ∧ ∀ n, g' (φ₂ n) = g n)
    (evf : N ≃+ M) (hevf : ∀ (r : R) n, evf (σS r • n) = σC (c r) • evf n)
    (evq : Q ≃+ P) (hevq : ∀ (r : A) n, evq (σA r • n) = σD (b r) • evq n)
    (m : N' →ₗ[OA] Q) (hmain : ∀ y, evq (m (φ₁ y)) = φ₂ (evf y)) :
    Function.Bijective m := by
  letI : Module R N := Module.compHom _ χS
  letI : Module A N' := Module.compHom _ χA
  letI : Module C M := Module.compHom _ χC
  letI : Module D P := Module.compHom _ χD
  have sS : ∀ (r : R) (n : N), r • n = σS r • n := fun r n => congrArg (· • n) (eS r)
  have sA : ∀ (r : A) (n : N'), r • n = σA r • n := fun r n => congrArg (· • n) (eA r)
  have sC : ∀ (r : C) (n : M), r • n = σC r • n := fun r n => congrArg (· • n) (eC r)
  have sD : ∀ (r : D) (n : P), r • n = σD r • n := fun r n => congrArg (· • n) (eD r)
  obtain ⟨add₁, smul₁, univ₁⟩ := E₁ sS sA
  obtain ⟨add₂, smul₂, univ₂⟩ := E₂ sC sD
  have hF : Function.Bijective (fun w => evq (m w)) :=
    bijective_of_universal_pushout a c b d hpush φ₁ add₁ smul₁ φ₂ add₂ smul₂ univ₁ univ₂
      evf evf.bijective (map_add evf) (fun r n => by rw [sS, hevf, sC])
      (fun w => evq (m w)) (fun x y => by rw [map_add, map_add])
      (fun r w => by rw [sA, map_smul, hevq, sD]) hmain
  exact (Function.Bijective.of_comp_iff' evq.bijective _).mp hF

end HodgeAtoms.Stack
