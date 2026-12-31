module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_axis_chart
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.extendedReesAlgebra

open Ideal.extendedReesAlgebra
/-- The graded fibre of a Rees quotient killing one parameter and
preserving the other embeds as a closed subscheme of their common zero. -/
theorem coneSpecialization_commonLift (B : CommRingCat.{0}) (u v : B)
    {A : Type} [CommRing A] (I : Ideal A)
    (φ : B ⟶ CommRingCat.of I.extendedReesAlgebra)
    (hs : Function.Surjective φ.hom)
    (hz : (φ u = tInv I ∧ φ v = 0) ∨ (φ u = 0 ∧ φ v = tInv I)) :
    let L : Ideal B := Ideal.span {u, v}
    let l := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk L))
    AlgebraicGeometry.IsClosedImmersion l ∧
      (∀ y : Spec B, y ∈ Set.range l ↔ u ∈ y.asIdeal ∧ v ∈ y.asIdeal) ∧
      ∃ i : Spec (.of I.AssociatedGraded) ⟶ Spec (.of (B ⧸ L)),
        AlgebraicGeometry.IsClosedImmersion i ∧
        i ≫ l = Spec.map (CommRingCat.ofHom (toAssociatedGraded I).toRingHom) ≫ Spec.map φ := by
  intro L l
  refine ⟨AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective, ?_, ?_⟩
  · intro y
    change (show PrimeSpectrum B from y) ∈ Set.range
      (PrimeSpectrum.comap (S := B ⧸ L) (Ideal.Quotient.mk L)) ↔ _
    rw [range_comap_of_surjective (B ⧸ L) (Ideal.Quotient.mk L) Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus]
    change L ≤ y.asIdeal ↔ _
    rw [show L = Ideal.span {u, v} from rfl, Ideal.span_le]
    exact Set.insert_subset_iff.trans (and_congr_right fun _ => Set.singleton_subset_iff)
  · let a := (toAssociatedGraded I).toRingHom.comp φ.hom
    have ha : L ≤ RingHom.ker a := by
      rw [show L = Ideal.span {u, v} from rfl, Ideal.span_le, Set.insert_subset_iff,
        Set.singleton_subset_iff]
      change toAssociatedGraded I (φ u) = 0 ∧ toAssociatedGraded I (φ v) = 0
      rcases hz with ⟨h, g⟩ | ⟨h, g⟩ <;> simp [h, g, toAssociatedGraded_tInv]
    let f := Ideal.Quotient.lift L a ha
    have hf : Function.Surjective f := by
      intro y
      obtain ⟨x, hx⟩ := ((toAssociatedGraded_surjective I).comp hs) y
      exact ⟨Ideal.Quotient.mk L x, hx⟩
    refine ⟨Spec.map (CommRingCat.ofHom f), AlgebraicGeometry.IsClosedImmersion.spec_of_surjective _ hf, ?_⟩
    unfold l
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl

end HodgeAtoms.Stack
