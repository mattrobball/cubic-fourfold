module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Basic

public section
namespace HodgeAtoms
open scoped Classical
/-- An equivalence of shapes identifies the occupied slots, their degrees
and the ordering of the input marks on each branch. -/
theorem bigJFixed_reference_order {s m n l : ℕ} {I D : Type} [Zero D]
    (σ : Fin m → Fin s) (δ : Fin s → D) (u : Fin n ↪ Fin s)
    (τ : Fin m → Fin l) (deg : I → D) (slot : I ↪ Fin l) (count : I → ℕ)
    (e : ({w : Fin l // w ∉ Set.range slot} ⊕ (Σ j, Fin (count j))) ≃ Fin m)
    (ρ : Fin s ≃ Fin l) (hτ : τ = ρ ∘ σ)
    (hδ : Function.extend slot deg (fun _ => 0) = δ ∘ ρ.symm) :
    let L := fun w => Finset.univ.filter fun a => σ a = w
    let K := fun w => Finset.univ.filter fun a => τ a = w
    (∀ w, w ∉ Set.range u ↔ (L w).card = 1 ∧ δ w = 0) →
    (∀ w : {w // w ∉ Set.range slot}, K w.val = {e (.inl w)}) →
    (∀ j, ∃ p : Fin (K (slot j)).card ≃ Fin (count j),
      ∀ a, (K (slot j)).orderEmbOfFin rfl a = e (.inr ⟨j,p a⟩)) →
    (∀ j, deg j = 0 → 3 ≤ count j + 1) →
    (∀ a : Fin m, σ a ∉ Set.range u →
      ∃ w : {w // w ∉ Set.range slot}, w.val = ρ (σ a) ∧ e (.inl w) = a) ∧
    ∃ π : Fin n ≃ I, (∀ j, ρ (u j) = slot (π j)) ∧ (∀ j, deg (π j) = δ (u j)) ∧
      ∀ j, ∃ p : Fin (L (u j)).card ≃ Fin (count (π j)),
        ∀ a, (L (u j)).orderEmbOfFin rfl a = e (.inr ⟨π j,p a⟩) := by
  intro L K free singleton labels stable
  have eq (w) : K (ρ w) = L w := by
    ext b
    simp [K,L,hτ]
  have val (w) : Function.extend slot deg (fun _ => 0) (ρ w) = δ w := by
    rw [hδ,Function.comp_apply,Equiv.symm_apply_apply]
  have occ (w) : ρ w ∈ Set.range slot ↔ w ∈ Set.range u := by
    constructor
    · rintro ⟨j,hj⟩
      by_contra hw
      obtain ⟨h1,h0⟩ := (free w).mp hw
      rw [← eq,← hj] at h1
      rw [← val,← hj,slot.injective.extend_apply] at h0
      obtain ⟨p,_⟩ := labels j
      have size := Fin.equiv_iff_eq.mp ⟨p⟩
      have := stable j h0
      omega
    · intro h
      by_contra hn
      apply (free w).mpr _ h
      refine ⟨?_, (val w).symm.trans (Function.extend_apply' _ _ _ hn)⟩
      rw [← eq, singleton ⟨ρ w,hn⟩,Finset.card_singleton]
  constructor
  · intro a h
    let w : {w // w ∉ Set.range slot} := ⟨ρ (σ a),fun he => h ((occ _).mp he)⟩
    refine ⟨w,rfl,?_⟩
    have mem : a ∈ K w.val := (eq (σ a)).symm ▸
      (show a ∈ L (σ a) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    exact (Finset.mem_singleton.mp ((singleton w).le mem)).symm
  choose p hp using fun j => (occ (u j)).mpr ⟨j,rfl⟩
  have bij : Function.Bijective p := by
    constructor
    · intro a b h
      apply u.injective
      apply ρ.injective
      rw [← hp,← hp,h]
    · intro b
      obtain ⟨w,hw⟩ := ρ.surjective (slot b)
      obtain ⟨j,rfl⟩ := (occ w).mp ⟨b,hw.symm⟩
      exact ⟨j,slot.injective ((hp j).trans hw)⟩
  refine ⟨Equiv.ofBijective p bij,fun j => (hp j).symm,?_,?_⟩
  · intro j
    change deg (p j) = _
    rw [← val,← hp,slot.injective.extend_apply]
  · intro j
    rw [← eq (u j),← hp j]
    exact labels (p j)
end HodgeAtoms
