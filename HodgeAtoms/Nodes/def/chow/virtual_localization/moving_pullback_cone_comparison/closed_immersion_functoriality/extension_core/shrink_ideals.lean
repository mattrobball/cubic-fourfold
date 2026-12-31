module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Noetherian.Basic

public section
namespace HodgeAtoms.Stack

/-- Two pairs of nested centres which agree modulo the square of the smaller ideal coincide near its vanishing locus. -/
theorem coneSpecialization_shrinkIdeals {S : Type} [CommRing S] [IsNoetherianRing S]
    (I J U V : Ideal S) (le : I ≤ J)
    (hi : U ⊔ I ^ 2 = I) (hj : V ⊔ I ^ 2 = J) :
    ∃ r : S, r - 1 ∈ I ∧ ∀ {A : Type} [CommRing A] (f : S →+* A), IsUnit (f r) →
      I.map f = U.map f ∧ J.map f = V.map f := by
  have aux (K W : Ideal S) (h : I ≤ K) (e : W ⊔ I ^ 2 = K) :
      ∃ r : S, r - 1 ∈ I ∧ ∀ z ∈ K, r * z ∈ W := by
    have hle : K ≤ W ⊔ I • K := by
      change K ≤ W ⊔ I * K
      exact e.ge.trans (sup_le_sup_left (by rw [pow_two]; exact Ideal.mul_mono le_rfl h) _)
    obtain ⟨r, hr, he⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (IsNoetherian.noetherian K) le_rfl hle
    exact ⟨r, hr, fun z hz => he (Submodule.smul_mem_pointwise_smul z r K hz)⟩
  obtain ⟨r, hr, er⟩ := aux I U le_rfl hi
  obtain ⟨s, hs, es⟩ := aux J V le hj
  refine ⟨r * s, ?_, ?_⟩
  · rw [show r * s - 1 = r * (s - 1) + (r - 1) by ring]
    exact I.add_mem (I.mul_mem_left _ hs) hr
  intro A _ f hu
  rw [map_mul, IsUnit.mul_iff] at hu
  have eq (K W : Ideal S) (e : W ⊔ I ^ 2 = K) (t : S) (ht : IsUnit (f t))
      (m : ∀ z ∈ K, t * z ∈ W) : K.map f = W.map f := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono (le_sup_left.trans e.le))
    intro z hz
    have mem := Ideal.mem_map_of_mem f (m z hz)
    rw [map_mul] at mem
    obtain ⟨u, eu⟩ := ht
    rw [← eu] at mem
    exact Ideal.mem_comap.mpr (by simpa using (W.map f).mul_mem_left (↑u⁻¹ : A) mem)
  exact ⟨eq I U hi r hu.1 er, eq J V hj s hu.2 es⟩

end HodgeAtoms.Stack
