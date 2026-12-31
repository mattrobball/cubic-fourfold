module
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.GroupTheory.OrderOfElement
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineComponents

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A uniform positive power of every automorphism of a Noetherian scheme preserves all irreducible components, as do its multiples. -/
theorem bigJFixed_component_power {X : Scheme.{0}} [IsNoetherian X] :
    ∃ n : ℕ, 0 < n ∧ ∀ (e : Aut X) (m : ℕ) (Z : Set X), Z ∈ irreducibleComponents X →
      (e ^ (n * m)).asIso.hom '' Z = Z := by
  classical
  letI : Fintype {Z : Set X // Z ∈ irreducibleComponents X} :=
    finite_irreducibleComponents_of_isNoetherian.fintype
  have exists_perm : ∀ e : Aut X, ∃ σ : Equiv.Perm {Z : Set X // Z ∈ irreducibleComponents X},
      ∀ Z, (σ Z).1 = e.asIso.hom '' Z.1 := by
    intro e
    refine ⟨{
      toFun := fun Z => ⟨Scheme.homeoOfIso e.asIso '' Z.1,
        Stacks.Homeomorph.image_mem_irreducibleComponents _ Z.2⟩
      invFun := fun Z => ⟨(Scheme.homeoOfIso e.asIso).symm '' Z.1,
        Stacks.Homeomorph.image_mem_irreducibleComponents _ Z.2⟩
      left_inv := ?_
      right_inv := ?_ }, ?_⟩
    · intro Z
      apply Subtype.ext
      show (Scheme.homeoOfIso e.asIso).symm '' (Scheme.homeoOfIso e.asIso '' Z.1) = Z.1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hy
        rw [Homeomorph.symm_apply_apply]
        exact hz
      · intro hx
        exact ⟨Scheme.homeoOfIso e.asIso x, ⟨x, hx, rfl⟩, by
          rw [Homeomorph.symm_apply_apply]⟩
    · intro Z
      apply Subtype.ext
      show Scheme.homeoOfIso e.asIso '' ((Scheme.homeoOfIso e.asIso).symm '' Z.1) = Z.1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hy
        rw [Homeomorph.apply_symm_apply]
        exact hz
      · intro hx
        exact ⟨(Scheme.homeoOfIso e.asIso).symm x, ⟨x, hx, rfl⟩, by
          rw [Homeomorph.apply_symm_apply]⟩
    · intro Z
      show Scheme.homeoOfIso e.asIso '' Z.1 = e.asIso.hom '' Z.1
      congr 1
  choose σ hσ using exists_perm
  have hpow : ∀ (k : ℕ) (e : Aut X) (Z : {Z : Set X // Z ∈ irreducibleComponents X}),
      (e ^ k).asIso.hom '' Z.1 = (((σ e) ^ k) Z).1 := by
    intro k
    induction k with
    | zero =>
      intro e Z
      simp
    | succ k ih =>
      intro e Z
      have step1 : (e ^ (k + 1)).asIso.hom '' Z.1 =
          (e ^ k).asIso.hom '' (e.asIso.hom '' Z.1) := by
        rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, Set.image_image]
        congr 1
      rw [step1, ← hσ e Z, ih e ((σ e) Z), pow_succ, Equiv.Perm.mul_apply]
  refine ⟨Fintype.card (Equiv.Perm {Z : Set X // Z ∈ irreducibleComponents X}),
    Fintype.card_pos, ?_⟩
  intro e m Z hZ
  have h1 : (σ e) ^ (Fintype.card (Equiv.Perm {Z : Set X // Z ∈ irreducibleComponents X}) * m) = 1 := by
    rw [pow_mul, pow_card_eq_one, one_pow]
  have h := hpow (Fintype.card (Equiv.Perm {Z : Set X // Z ∈ irreducibleComponents X}) * m) e ⟨Z, hZ⟩
  rw [h1] at h
  simpa only [Equiv.Perm.coe_one, id_eq, Subtype.coe_mk] using h

end HodgeAtoms
