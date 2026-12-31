module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Derivation
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace HodgeAtoms.ESeries

open TauCeti

/-- The `R`-subalgebra of the Novikov series `TauCeti.NovikovSeries R M energy` whose support
meets only finitely many `degree`-values. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation.finite_degree_subalgebra"]
noncomputable def finiteDegreeSubalgebra {R M : Type*} [CommRing R] [AddCommMonoid M]
    (degree : M →+ ℤ) (energy : M →+ ℝ) :
    Subalgebra R (NovikovSeries R M energy) where
  carrier := {a | (degree '' a.support).Finite}
  zero_mem' := by
    change (degree '' (0 : NovikovSeries R M energy).support).Finite
    simp [NovikovSeries.support_zero]
  add_mem' := by
    intro a b ha hb
    have ha' : (degree '' a.support).Finite := ha
    have hb' : (degree '' b.support).Finite := hb
    refine (ha'.union hb').subset ?_
    rintro w ⟨f, hf, rfl⟩
    rcases NovikovSeries.support_add_subset a b hf with hx | hx
    · exact Or.inl ⟨f, hx, rfl⟩
    · exact Or.inr ⟨f, hx, rfl⟩
  mul_mem' := by
    intro a b ha hb
    have ha' : (degree '' a.support).Finite := ha
    have hb' : (degree '' b.support).Finite := hb
    refine (ha'.image2 (· + ·) hb').subset ?_
    rintro w ⟨f, hf, rfl⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp (NovikovSeries.support_mul_subset a b hf)
    exact ⟨degree x, ⟨x, hx, rfl⟩, degree y, ⟨y, hy, rfl⟩, by rw [← hxy, map_add]⟩
  algebraMap_mem' := by
    classical
    intro c
    change (degree '' (NovikovSeries.single (0 : M) c :
      NovikovSeries R M energy).support).Finite
    refine (Set.finite_singleton (degree 0)).subset ?_
    rintro w ⟨f, hf, rfl⟩
    have hf0 : f = 0 := by
      by_contra h
      exact (NovikovSeries.mem_support.mp hf) (NovikovSeries.coeff_single_of_ne h c)
    simp [hf0]


end HodgeAtoms.ESeries
