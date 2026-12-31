module
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.GroupTheory.OrderOfElement

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A finite collection of automorphisms defined by preservation of two
maps and a set has a common positive exponent. -/
theorem bigJFixed_finite_period {X S Y : Scheme.{0}} (p : X ⟶ S) (f : X ⟶ Y)
    (W : Set X) (hf : Finite {σ : X ≅ X // σ.hom ≫ p = p ∧
      (∀ x ∈ W, σ.hom x ∈ W) ∧ σ.hom ≫ f = f}) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ σ : X ≅ X, σ.hom ≫ p = p →
      (∀ x ∈ W, σ.hom x ∈ W) → σ.hom ≫ f = f → Aut.of σ ^ M = 1 := by
  have : Finite {σ : X ≅ X // σ.hom ≫ p = p ∧
      (∀ x ∈ W, σ.hom x ∈ W) ∧ σ.hom ≫ f = f} := hf
  have : Fintype {σ : X ≅ X // σ.hom ≫ p = p ∧
      (∀ x ∈ W, σ.hom x ∈ W) ∧ σ.hom ≫ f = f} := Fintype.ofFinite _
  have : DecidableEq {σ : X ≅ X // σ.hom ≫ p = p ∧
      (∀ x ∈ W, σ.hom x ∈ W) ∧ σ.hom ≫ f = f} := Classical.decEq _
  refine ⟨Fintype.card (Equiv.Perm {σ : X ≅ X // σ.hom ≫ p = p ∧
      (∀ x ∈ W, σ.hom x ∈ W) ∧ σ.hom ≫ f = f}), Fintype.card_ne_zero, ?_⟩
  intro σ hp hW hfσ
  let φ : {τ : X ≅ X // τ.hom ≫ p = p ∧ (∀ x ∈ W, τ.hom x ∈ W) ∧
        τ.hom ≫ f = f} →
      {τ : X ≅ X // τ.hom ≫ p = p ∧ (∀ x ∈ W, τ.hom x ∈ W) ∧
        τ.hom ≫ f = f} := fun a =>
    ⟨a.1 ≪≫ σ, by
      refine ⟨?_, ?_, ?_⟩
      · show (a.1.hom ≫ σ.hom) ≫ p = p
        rw [Category.assoc, hp, a.2.1]
      · intro x hx
        have hcomp : (a.1 ≪≫ σ).hom x = σ.hom (a.1.hom x) :=
          Scheme.Hom.comp_apply a.1.hom σ.hom x
        rw [hcomp]
        exact hW _ (a.2.2.1 x hx)
      · show (a.1.hom ≫ σ.hom) ≫ f = f
        rw [Category.assoc, hfσ, a.2.2.2]⟩
  have hφval : ∀ a : {τ : X ≅ X // τ.hom ≫ p = p ∧ (∀ x ∈ W, τ.hom x ∈ W) ∧
        τ.hom ≫ f = f}, (φ a).1 = a.1 ≪≫ σ := fun a => rfl
  have hinj : Function.Injective φ := by
    intro a b hab
    have h2 : a.1 ≪≫ σ = b.1 ≪≫ σ := by
      rw [← hφval a, ← hφval b, hab]
    have hhom : a.1.hom ≫ σ.hom = b.1.hom ≫ σ.hom := congrArg Iso.hom h2
    have h1 : a.1.hom = b.1.hom := (cancel_mono σ.hom).mp hhom
    exact Subtype.ext (Iso.ext h1)
  let e : Equiv.Perm {τ : X ≅ X // τ.hom ≫ p = p ∧
        (∀ x ∈ W, τ.hom x ∈ W) ∧ τ.hom ≫ f = f} :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hinj)
  have he : ∀ a : {τ : X ≅ X // τ.hom ≫ p = p ∧ (∀ x ∈ W, τ.hom x ∈ W) ∧
        τ.hom ≫ f = f}, (e a).1 = a.1 ≪≫ σ := fun a => hφval a
  let idA : {τ : X ≅ X // τ.hom ≫ p = p ∧ (∀ x ∈ W, τ.hom x ∈ W) ∧
        τ.hom ≫ f = f} :=
    ⟨Iso.refl X, by
      refine ⟨?_, ?_, ?_⟩
      · exact Category.id_comp p
      · intro x hx
        exact hx
      · exact Category.id_comp f⟩
  have key : ∀ k : ℕ, ((e ^ k) idA).1 = (Aut.of σ ^ k).asIso := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h2 : (Aut.of σ ^ (k + 1)).asIso =
          (Aut.of σ ^ k).asIso ≪≫ σ := by
        rw [pow_succ', Aut.mul_asIso]
      rw [h2, pow_succ', Equiv.Perm.mul_apply, he, ih]
  have hpow := pow_card_eq_one (x := e)
  have happ := key (Fintype.card (Equiv.Perm {τ : X ≅ X // τ.hom ≫ p = p ∧
      (∀ x ∈ W, τ.hom x ∈ W) ∧ τ.hom ≫ f = f}))
  rw [hpow] at happ
  exact Aut.ext happ.symm

end HodgeAtoms
