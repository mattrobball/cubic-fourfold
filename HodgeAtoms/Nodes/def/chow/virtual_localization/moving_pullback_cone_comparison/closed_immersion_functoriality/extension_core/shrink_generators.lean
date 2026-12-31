module
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring
public section
open scoped Pointwise
namespace HodgeAtoms.Stack

/-- Generators modulo the first neighbourhood generate both nested ideals on
one basic open containing the smaller closed subscheme. -/
theorem coneSpecialization_shrinkGenerators {R σ δ : Type} [CommRing R] [IsNoetherianRing R]
    (I J : Ideal R) (α : σ → R) (β : δ → R)
    (ha : I = Ideal.span (Set.range α) ⊔ J * I)
    (hb : J = I ⊔ Ideal.span (Set.range β) ⊔ J ^ 2) :
    ∃ r : R, r - 1 ∈ J ∧
      ∀ {S : Type} [CommRing S] (f : R →+* S), IsUnit (f r) →
        I.map f = Ideal.span (Set.range (f ∘ α)) ∧
        J.map f = I.map f ⊔ Ideal.span (Set.range (f ∘ β)) := by
  have shrink (K L : Ideal R) (e : K = L ⊔ J * K) :
      ∃ r : R, r - 1 ∈ J ∧ ∀ {S : Type} [CommRing S] (f : R →+* S),
        IsUnit (f r) → K.map f = L.map f := by
    obtain ⟨r, hr, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := J) (N := L) (P := K) (IsNoetherian.noetherian K) le_rfl e.le
    refine ⟨r, hr, ?_⟩
    intro S _ f hu
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      (Ideal.map_mono (le_sup_left.trans e.ge))
    intro x hx
    change f x ∈ L.map f
    apply ((L.map f).unit_mul_mem_iff_mem hu).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f (h (Submodule.smul_mem_pointwise_smul x r K hx))
  obtain ⟨r, hr, h⟩ := shrink I _ ha
  rw [pow_two] at hb
  obtain ⟨s, hs, g⟩ := shrink J _ hb
  refine ⟨r * s, ?_, ?_⟩
  · rw [show r * s - 1 = r * (s - 1) + (r - 1) by ring]
    exact J.add_mem (J.mul_mem_left r hs) hr
  · intro S _ f hu
    rw [map_mul, IsUnit.mul_iff] at hu
    constructor
    · rw [h f hu.1, Ideal.map_span, Set.range_comp]
    · rw [g f hu.2, Ideal.map_sup, Ideal.map_span, Set.range_comp]
end HodgeAtoms.Stack
