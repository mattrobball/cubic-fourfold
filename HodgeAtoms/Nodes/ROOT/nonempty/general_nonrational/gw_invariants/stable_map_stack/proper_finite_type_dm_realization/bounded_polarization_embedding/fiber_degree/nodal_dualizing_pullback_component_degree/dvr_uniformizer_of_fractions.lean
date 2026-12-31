module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

public section

open IsDiscreteValuationRing

namespace HodgeAtoms

/-- An injective map of discrete valuation rings `R → S` such that every element of `S` is a
fraction of elements of `R` sends uniformizers to uniformizers. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dvr_uniformizer_of_fractions"]
theorem irreducible_map_of_dvr_of_fractions {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (f : R →+* S) (hf : Function.Injective f)
    (hfrac : ∀ s : S, ∃ a b : R, f b ≠ 0 ∧ s * f b = f a) {ϖ : R} (hϖ : Irreducible ϖ) :
    Irreducible (f ϖ) := by
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨a, b, hb, hab⟩ := hfrac s
  have hb0 : b ≠ 0 := fun h => hb (by rw [h, map_zero])
  have ha0 : a ≠ 0 := fun h => mul_ne_zero hs.ne_zero hb (by rw [hab, h, map_zero])
  obtain ⟨m, x, rfl⟩ := eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨n, y, rfl⟩ := eq_unit_mul_pow_irreducible hb0 hϖ
  have hv : ∀ (z : Rˣ) (k : ℕ), addVal S (f (z * ϖ ^ k)) = k * addVal S (f ϖ) := by
    intro z k
    rw [map_mul, map_pow, addVal_mul, addVal_pow, nsmul_eq_mul]
    have hz : addVal S (f z) = 0 := addVal_eq_zero_of_unit (Units.map (f : R →* S) z)
    rw [hz, zero_add]
  have hϖ0 : f ϖ ≠ 0 := (map_ne_zero_iff f hf).mpr hϖ.ne_zero
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (fun h => hϖ0 (addVal_eq_top_iff.mp h))
  have h := congrArg (addVal S) hab
  rw [addVal_mul, addVal_uniformizer hs, hv, hv, ← hk] at h
  have h' : 1 + n * k = m * k := by exact_mod_cast h
  have hk1 : k = 1 := Nat.dvd_one.mp
    ((Nat.dvd_add_left (Dvd.intro_left n rfl)).mp (h' ▸ Dvd.intro_left m rfl))
  have has : Associated (f ϖ) s := (addVal_eq_iff_associated _ _).mp (by
    rw [← hk, hk1, addVal_uniformizer hs, Nat.cast_one])
  exact has.symm.irreducible hs

end HodgeAtoms
