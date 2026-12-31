module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_order
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointCoheight
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.GenericPointGeneralizing
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLine

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack

/-- At a generic point of a smooth fibre, the contribution of a
principal cycle on a closed integral subscheme agrees with the
contribution on its integral base change. -/
theorem regularSpecialization_smoothDivisor {V W X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral V] [AlgebraicGeometry.IsIntegral W]
    [IsLocallyNoetherian V] [IsLocallyNoetherian W]
    {p : X ⟶ Y} [Smooth p] {q : V ⟶ W} [IsDominant q]
    {i : V ⟶ X} [AlgebraicGeometry.IsClosedImmersion i]
    {j : W ⟶ Y} [AlgebraicGeometry.IsClosedImmersion j]
    (sq : IsPullback i q p j) (x : X) (hx : p.asFiber x ∈ genericPoints (p.fiber (p x)))
    (r : W.functionFieldˣ) :
    AlgebraicCycle.map i height height
      (AlgebraicCycle.div (Units.map q.functionFieldMap.hom.toMonoidHom r)) x =
    AlgebraicCycle.map j height height (AlgebraicCycle.div r) (p x) := by
  by_cases h : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := h
    have hq : Smooth q := MorphismProperty.of_isPullback sq (inferInstance : Smooth p)
    have comm (w : V) : p (i w) = j (q w) := by
      change (i ≫ p) w = (q ≫ j) w
      rw [sq.w]
    have hz : q.asFiber z ∈ genericPoints (q.fiber (q z)) := by
      apply (Stacks.AlgebraicGeometry.mem_genericPoints_asFiber_iff q z).mpr
      intro w hw he
      apply i.isClosedEmbedding.injective
      apply (Stacks.AlgebraicGeometry.mem_genericPoints_asFiber_iff p (i z)).mp hx _ (hw.map i.continuous)
      exact (comm w).trans ((congrArg j he).trans (comm z).symm)
    have hd := Stacks.AlgebraicGeometry.coheight_eq_coheight_base_of_asFiber_mem_genericPoints q hz
    rw [comm, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
      AlgebraicCycle.div_apply]
    by_cases h1 : coheight z = 1
    · exact regularSpecialization_smoothOrder q z h1 (hd.symm.trans h1) _
    · rw [V.ord_eq_zero_of_coheight_neq_one h1,
        W.ord_eq_zero_of_coheight_neq_one (fun h => h1 (hd.trans h))]
  · have hn : p x ∉ Set.range j := by
      intro h'
      apply h
      rw [Stacks.Chow.range_fst_of_isPullback sq]
      exact h'
    rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ h,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hn]

end HodgeAtoms.Stack
