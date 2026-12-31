module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Equiv.Basic

public section
namespace HodgeAtoms

/-- The assignment of original inputs to slots has singleton fibres
over free slots and enumerates each occupied fibre by the corresponding
branch inputs, in the order induced by the original numbering. -/
theorem bigJFixed_slot_fibres {s m : ℕ} {I : Type} (slot : I ↪ Fin s) (n : I → ℕ)
    (e : ({w : Fin s // w ∉ Set.range slot} ⊕ (Σ j, Fin (n j))) ≃ Fin m) :
    ∃ σ : Fin m → Fin s,
      let L := fun w => Finset.univ.filter fun b => σ b = w
      (∀ w : {w // w ∉ Set.range slot}, L w.val = {e (.inl w)}) ∧
      ∀ j, ∃ p : Fin (L (slot j)).card ≃ Fin (n j),
        ∀ a, (L (slot j)).orderEmbOfFin rfl a = e (.inr ⟨j,p a⟩) := by
  let σ : Fin m → Fin s := fun b => (e.symm b).elim Subtype.val (fun z => slot z.1)
  refine ⟨σ,?_⟩
  intro L
  have left (u) : σ (e (.inl u)) = u.val := by simp [σ]
  have right (j) (a : Fin (n j)) : σ (e (.inr ⟨j,a⟩)) = slot j := by simp [σ]
  constructor
  · intro w
    ext b
    simp only [L,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    obtain ⟨u|⟨j,a⟩,rfl⟩ := e.surjective b
    · rw [left]
      exact ⟨fun h => congrArg e (congrArg Sum.inl (Subtype.ext h)),
        fun h => congrArg Subtype.val (Sum.inl.inj (e.injective h))⟩
    · rw [right]
      exact ⟨fun h => (w.property ⟨j,h⟩).elim,fun h => by cases e.injective h⟩
  intro j
  let T := L (slot j)
  let f := T.orderEmbOfFin rfl
  have pick (a : Fin T.card) : ∃ b : Fin (n j), f a = e (.inr ⟨j,b⟩) := by
    have h : σ (f a) = slot j := (Finset.mem_filter.mp (T.orderEmbOfFin_mem rfl a)).2
    obtain ⟨w|⟨k,b⟩,hk⟩ := e.surjective (f a)
    · rw [← hk,left] at h
      exact (w.property ⟨j,h.symm⟩).elim
    · rw [← hk,right] at h
      obtain rfl := slot.injective h
      exact ⟨b,hk.symm⟩
  choose p hp using pick
  have bij : Function.Bijective p := by
    constructor
    · intro a b h
      apply f.injective
      rw [hp,hp,h]
    · intro b
      have mem : e (.inr ⟨j,b⟩) ∈ Set.range f := by
        rw [show Set.range f = (T : Set (Fin m)) from T.range_orderEmbOfFin rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,right j b⟩
      obtain ⟨a,ha⟩ := mem
      exact ⟨a,eq_of_heq (Sigma.mk.inj (Sum.inr.inj (e.injective ((hp a).symm.trans ha)))).2⟩
  exact ⟨Equiv.ofBijective p bij,hp⟩
end HodgeAtoms
