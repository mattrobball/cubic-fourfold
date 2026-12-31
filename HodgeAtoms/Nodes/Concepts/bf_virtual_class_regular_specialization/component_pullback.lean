module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_field
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Morphism.KerChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLine

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- For a smooth morphism with geometrically integral fibres, the reduced
closure of a generic fibre point is the base change of the reduced
closure of the point downstairs. -/
theorem regularSpecialization_componentPullback {X Y : Scheme.{0}}
    [IsLocallyNoetherian Y] (p : X ⟶ Y) [Smooth p] [GeometricallyIntegral p]
    (x : X) (hx : p.asFiber x ∈ genericPoints (p.fiber (p x))) :
    ∃ q : cycleComponent X x ⟶ cycleComponent Y (p x), IsDominant q ∧
      IsPullback (cycleComponentι X x) q p (cycleComponentι Y (p x)) := by
  let i := cycleComponentι X x
  let j := cycleComponentι Y (p x)
  let a := pullback.fst p j
  let b := pullback.snd p j
  let _ : IsLocallyNoetherian (cycleComponent Y (p x)) := LocallyOfFiniteType.isLocallyNoetherian j
  let _ : IsIntegral (pullback p j) :=
    GeometricallyIntegral.isIntegral_of_isLocallyNoetherian b
  have sq : IsPullback a b p j := IsPullback.of_hasPullback _ _
  have hr : Set.range a = Set.range i := by
    rw [Stacks.Chow.range_fst_of_isPullback sq]
    unfold i j
    rw [range_cycleComponentι, range_cycleComponentι,
      p.isOpenMap.preimage_closure_eq_closure_preimage p.continuous]
    apply le_antisymm
    · apply closure_minimal _ isClosed_closure
      rw [← p.range_fiberι]
      rintro _ ⟨z, rfl⟩
      apply specializes_iff_mem_closure.mp
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      have h := (genericPoint_specializes z).map (p.fiberι (p x)).continuous
      rw [← hx, p.fiberι_asFiber] at h
      exact h
    · exact closure_mono (Set.singleton_subset_iff.mpr rfl)
  have hk : i.ker = a.ker :=
    le_antisymm (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset _ _ hr.le)
      (Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset _ _ hr.ge)
  let e := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq _ _ hk
  have he : e.hom ≫ i = a := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq_hom_comp _ _ _
  obtain ⟨q, hd, hq⟩ := regularSpecialization_componentMap p x
  refine ⟨q, hd, sq.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
  · exact (Category.comp_id a).trans he.symm
  · rw [Iso.refl_hom, Category.comp_id]
    apply (cancel_mono j).mp
    rw [← sq.w, Category.assoc, hq, ← Category.assoc, he]
  · simp
  · simp [j]

end HodgeAtoms.Stack
