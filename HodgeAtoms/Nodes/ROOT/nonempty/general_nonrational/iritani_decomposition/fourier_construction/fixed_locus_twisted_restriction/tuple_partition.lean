module

public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- Reassemble ordered matching evaluations indexed by glued class and ambient component.
A tuple with a nonzero evaluation must have a represented glued class. The ambient component
index is allowed to depend on that class, and the piece on the equality witness. -/
theorem bigJFixed_tuple_partition (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    {T : Type*} [Fintype T] {M : Type*} [AddCommMonoid M]
    (glue : T → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : ↥(representedStableMapNumericalFiber Y d) → Type*) [∀ a, Fintype (C a)]
    (whole : T → M) (piece : ∀ a, C a → ∀ t, glue t = a.val.2 → M)
    (support : ∀ t, whole t ≠ 0 → glue t ∈ representedStableMapHomologyClasses Y.over d)
    (split : ∀ a t (h : glue t = a.val.2), (∑ c : C a, piece a c t h) = whole t) :
    (∑ a, ∑ c : C a, ∑ t, if h : glue t = a.val.2 then piece a c t h else 0) =
      ∑ t, whole t := by
  have inj : Function.Injective (fun a : ↥(representedStableMapNumericalFiber Y d) => a.val.2) := by
    intro a b eq
    exact Subtype.ext (Prod.ext (((mem_representedStableMapNumericalFiber Y d _).mp a.property).2.trans
      ((mem_representedStableMapNumericalFiber Y d _).mp b.property).2.symm) eq)
  simp_rw [show ∀ a, (∑ c : C a, ∑ t, if h : glue t = a.val.2 then piece a c t h else 0) =
      ∑ t, if glue t = a.val.2 then whole t else 0 from by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : glue t = a.val.2
    · simp only [dite_eq_left h, ite_eq_left h, split a t h]
    · simp [h]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : whole t = 0
  · simp [ht]
  let a : ↥(representedStableMapNumericalFiber Y d) :=
    ⟨(d, glue t), (mem_representedStableMapNumericalFiber Y d _).mpr ⟨support t ht, rfl⟩⟩
  rw [Finset.sum_eq_single a]
  · exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right fun h => hb (inj h.symm)
  · simp

end HodgeAtoms
