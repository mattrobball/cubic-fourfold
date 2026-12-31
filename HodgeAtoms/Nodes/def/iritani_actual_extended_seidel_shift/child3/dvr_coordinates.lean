module

public import StacksFrontier.RingTheory.DiscreteValuationRing.EqualCharacteristicStructure
import StacksFrontier.RingTheory.DiscreteValuationRing.EppCompletionInput
import Mathlib.RingTheory.AdicCompletion.LocalRing

public noncomputable section
open IsLocalRing
namespace HodgeAtoms

/-- Choose a formal parameter while retaining the prescribed coefficient field. -/
theorem seidelCompleteDvrCoordinates {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A]
    (i : k →+* A) (hi : Function.Bijective ((residue A).comp i)) :
    ∃ e : PowerSeries k ≃+* A, ∀ c, e (PowerSeries.C c) = i c := by
  let e := RingEquiv.ofBijective ((residue A).comp i) hi
  let σ := i.comp e.symm.toRingHom
  have hσ : (residue A).comp σ = RingHom.id (ResidueField A) := by
    ext x
    exact e.apply_symm_apply x
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨F,hFX,hFC⟩ := Stacks.EppTheorem.exists_powerSeries_ringHom
    (maximalIdeal A) σ π ((mem_maximalIdeal π).mpr hπ.not_isUnit)
  have hinj : Function.Injective F :=
    Stacks.EppTheorem.injective_of_map_irreducible_ne_zero F
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
        PowerSeries.maximalIdeal_eq_span_X) (hFX ▸ hπ.ne_zero)
  have hsurj := Stacks.EppTheorem.surjective_of_residue_comp_eq_id hσ hπ hFX hFC
  let G := PowerSeries.map e.toRingHom
  have hG : Function.Bijective G :=
    ⟨PowerSeries.map_injective _ e.injective,PowerSeries.map_surjective _ e.surjective⟩
  refine ⟨RingEquiv.ofBijective (F.comp G) ((show Function.Bijective F from
    ⟨hinj,hsurj⟩).comp hG),fun c => ?_⟩
  change F (PowerSeries.map e.toRingHom (PowerSeries.C c)) = _
  rw [PowerSeries.map_C]
  exact (RingHom.congr_fun hFC (e c)).trans (congrArg i (e.symm_apply_apply c))

/-- A DVR with a chosen coefficient field maps injectively and locally to
power series over that same field by passing to its completion. -/
theorem seidelDvrSeriesEmbedding {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (i : k →+* R)
    (hi : Function.Bijective ((residue R).comp i)) :
    ∃ f : R →+* PowerSeries k, Function.Injective f ∧ IsLocalHom f ∧
      ∀ c, f (i c) = PowerSeries.C c := by
  let A := AdicCompletion (maximalIdeal R) R
  let a := algebraMap R A
  have ha : Function.Bijective (ResidueField.map a) :=
    AdicCompletion.residueField_map_bijective R
  have h : Function.Bijective ((residue A).comp (a.comp i)) := by
    have he : (residue A).comp (a.comp i) =
        (ResidueField.map a).comp ((residue R).comp i) := by
      ext x
      exact (ResidueField.map_residue a (i x)).symm
    rw [he]
    exact ha.comp hi
  obtain ⟨e,he⟩ := seidelCompleteDvrCoordinates (a.comp i) h
  refine ⟨e.symm.toRingHom.comp a,e.symm.injective.comp
    (FaithfulSMul.algebraMap_injective R A),?_,fun c => ?_⟩
  · refine ⟨fun x hx => isUnit_of_map_unit a x ?_⟩
    change IsUnit (e.symm (a x)) at hx
    simpa using hx.map e
  · exact e.symm_apply_eq.mpr (he c).symm

end HodgeAtoms
