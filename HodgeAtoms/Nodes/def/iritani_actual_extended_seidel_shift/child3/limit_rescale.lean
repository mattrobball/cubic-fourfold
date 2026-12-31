module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.dvr_residue
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.dvr_coordinates
public import TauCeti.RingTheory.PowerSeries.Rescale
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

public noncomputable section
open IsLocalRing PowerSeries
namespace HodgeAtoms

/-- After a finite extension at a chosen place, pass back to formal arcs
over the same ground field. The original parameter has positive finite order. -/
theorem seidelReductionArc {k K : Type} [Field k] [IsAlgClosed k] [Field K]
    [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    (E : TauCeti.FiniteDVRExtension (PowerSeries k) K) :
    ∃ f : E.localRing →+* PowerSeries k, Function.Injective f ∧
      (∀ c, f (algebraMap (PowerSeries k) E.localRing (C c)) = C c) ∧
      f (algebraMap (PowerSeries k) E.localRing X) ≠ 0 ∧
      ¬ IsUnit (f (algebraMap (PowerSeries k) E.localRing X)) := by
  let r := algebraMap (PowerSeries k) E.localRing
  have hb : Function.Bijective ((residue (PowerSeries k)).comp C) := by
    refine ⟨RingHom.injective _,fun z => ?_⟩
    obtain ⟨x,rfl⟩ := residue_surjective z
    refine ⟨constantCoeff x,?_⟩
    change residue (PowerSeries k) (C (constantCoeff x)) = residue (PowerSeries k) x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ker_coeff_eq_max_ideal,
      RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
  letI : IsAlgClosed (ResidueField (PowerSeries k)) :=
    IsAlgClosed.of_ringEquiv k _ (RingEquiv.ofBijective _ hb)
  have hc : Function.Bijective ((residue E.localRing).comp (r.comp C)) := by
    have he : (residue E.localRing).comp (r.comp C) =
        (ResidueField.map r).comp ((residue (PowerSeries k)).comp C) := by
      ext c
      exact (ResidueField.map_residue r (C c)).symm
    rw [he]
    exact (seidelDvrResidue E).comp hb
  obtain ⟨f,hf,hl,hc'⟩ := seidelDvrSeriesEmbedding (r.comp C) hc
  refine ⟨f,hf,hc',?_,?_⟩
  · exact (map_ne_zero_iff f hf).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (PowerSeries k) E.localRing)).mpr X_ne_zero)
  · intro h
    have hx := IsUnit.of_map r X (IsUnit.of_map f (r X) h)
    exact ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
      (maximalIdeal_eq_span_X (k := k))).not_isUnit hx

/-- Rescaling the formal parameter multiplies a given nonzero arc through
the origin by a unit with any prescribed nonzero constant coefficient. -/
theorem seidelLimitRescale {k : Type} [Field k] [IsAlgClosed k]
    (t : PowerSeries k) (ht : t ≠ 0) (hu : ¬ IsUnit t) (c : kˣ) :
    ∃ (r : PowerSeries k →+* PowerSeries k) (u : (PowerSeries k)ˣ),
      Function.Injective r ∧ (∀ a, r (C a) = C a) ∧
      (∀ f, constantCoeff (r f) = constantCoeff f) ∧
      r t = (u : PowerSeries k) * t ∧ constantCoeff (u : PowerSeries k) = c := by
  obtain ⟨n,w,hw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr maximalIdeal_eq_span_X)
  have hn : 0 < n := Nat.pos_of_ne_zero (by
    intro h
    rw [h,pow_zero,mul_one] at hw
    exact hu (hw.symm ▸ w.isUnit))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (c : k) hn
  have ha₀ : a ≠ 0 := by
    intro e
    rw [e,zero_pow hn.ne'] at ha
    exact c.ne_zero ha.symm
  let u := Units.map (rescale a).toMonoidHom w *
    Units.map (C : k →+* PowerSeries k).toMonoidHom c * w⁻¹
  refine ⟨rescale a,u,rescale_injective ha₀,rescale_C a,constantCoeff_rescale a,?_,?_⟩
  · change rescale a t = rescale a (w : PowerSeries k) * C (c : k) *
      (↑w⁻¹ : PowerSeries k) * t
    rw [hw,map_mul,map_pow,rescale_X,mul_pow,← map_pow,ha]
    simp only [mul_assoc,Units.inv_mul_cancel_left]
  · change constantCoeff (rescale a (w : PowerSeries k) * C (c : k) *
      (↑w⁻¹ : PowerSeries k)) = _
    rw [map_mul,map_mul,constantCoeff_rescale,constantCoeff_C,mul_comm _ (c : k),
      mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one]

end HodgeAtoms
