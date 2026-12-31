module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom.exponent_zero_ring_hom
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.constant_term_ring_hom"]
theorem constant_term_ring_hom {M K I : Type*} [AddCommMonoid M] [CommRing K] [Finite I]
    (e : M →+ ℝ) (positive : ∀ m : M, m ≠ 0 → 0 < e m) :
    ∃ (q0 : TauCeti.NovikovSeries K M e →+* K)
      (qT : MvPowerSeries I (TauCeti.NovikovSeries K M e) →+* TauCeti.NovikovSeries K M e)
      (qQ : MvPowerSeries I (TauCeti.NovikovSeries K M e) →+* K),
    (∀ a, q0 a = a.coeff 0) ∧
    (∀ s, qT s = MvPowerSeries.coeff 0 s) ∧
    (∀ s, qQ s = (MvPowerSeries.coeff 0 s).coeff 0) ∧
    qQ = q0.comp qT := by
  -- Obtain the exponent-zero ring hom and its characterizing equation.
  obtain ⟨q0, hq0⟩ := ESeries.exponentZeroRingHom (M := M) (K := K) e positive
  -- Take qT to be the constant-coefficient map and qQ the composite.
  -- Type annotations guide the Semiring instance for the Novikov series.
  refine ⟨q0, (MvPowerSeries.constantCoeff : MvPowerSeries I (TauCeti.NovikovSeries K M e) →+* _),
    q0.comp (MvPowerSeries.constantCoeff : MvPowerSeries I (TauCeti.NovikovSeries K M e) →+* _),
    hq0, ?_, ?_, rfl⟩
  · -- qT s = MvPowerSeries.coeff 0 s
    intro s
    exact (MvPowerSeries.coeff_zero_eq_constantCoeff_apply s).symm
  · -- qQ s = (MvPowerSeries.coeff 0 s).coeff 0
    intro s
    rw [RingHom.comp_apply, hq0, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply s]
