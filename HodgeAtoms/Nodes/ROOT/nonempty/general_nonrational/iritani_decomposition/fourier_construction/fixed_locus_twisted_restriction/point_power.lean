module
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.GroupTheory.OrderOfElement


public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A uniform positive power fixes a given finite set pointwise for all automorphisms mapping it into itself. -/
theorem bigJFixed_point_power {X : Scheme.{0}} (W : Set X) (hW : W.Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ (e : Aut X), Set.MapsTo e.asIso.hom W W →
      ∀ x ∈ W, (e ^ n).asIso.hom x = x := by
  classical
  haveI : Fintype W := hW.fintype
  refine ⟨Fintype.card (Equiv.Perm W), Fintype.card_pos, ?_⟩
  intro e he x hx
  set f : W → W := fun y ↦ ⟨e.asIso.hom y.1, he y.2⟩ with hf_def
  have hf_val : ∀ y : W, (f y).1 = e.asIso.hom y.1 := by
    intro y
    simp [hf_def]
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
    rw [hf_val a, hf_val b] at hval
    apply Subtype.ext
    apply (Scheme.homeoOfIso e.asIso).injective
    rw [Scheme.homeoOfIso_apply, Scheme.homeoOfIso_apply]
    exact hval
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  set σ : Equiv.Perm W := Equiv.ofBijective f hbij with hσ_def
  have hσ_apply : ∀ y : W, σ y = f y := fun y ↦ Equiv.ofBijective_apply f hbij y
  have hpow : ∀ k : ℕ, ∀ y : W, (e ^ k).asIso.hom y.1 = ((σ ^ k) y).1 := by
    intro k
    induction k with
    | zero =>
      intro y
      simp [Aut.one_asIso]
    | succ k ih =>
      intro y
      have step1 : (e ^ (k + 1)).asIso.hom y.1
          = (e ^ k).asIso.hom (e.asIso.hom y.1) := by
        rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_apply]
      rw [step1, ← hf_val y, ih (f y), pow_succ, Equiv.Perm.mul_apply, hσ_apply y]
  have hcard : σ ^ Fintype.card (Equiv.Perm W) = 1 := pow_card_eq_one
  have hfin := hpow (Fintype.card (Equiv.Perm W)) ⟨x, hx⟩
  rw [hcard] at hfin
  simpa using hfin

end HodgeAtoms
