module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
@[expose] public section

namespace HodgeAtoms

/-- The Hodge pieces vanish when either Hodge index exceeds the complex dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.hodge_type_range"]
theorem hodgeTypeRange
    (X : CategoryTheory.Over (AlgebraicGeometry.Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.Smooth X.hom]
    (p q n : ℤ)
    (h : (TopologicalSpace.dim X.left : ℤ) < p ∨
      (TopologicalSpace.dim X.left : ℤ) < q) :
    AlgebraicGeometry.ComplexPoint.hodgePiece X p q n = ⊥ := by
  rcases h with hp | hq
  · exact AlgebraicGeometry.ComplexPoint.hodgePiece_eq_bot_of_lt X hp q n
  · apply le_antisymm _ bot_le
    intro α hα
    rw [AlgebraicGeometry.ComplexPoint.mem_hodgePiece_iff] at hα
    obtain ⟨_, hq_mem⟩ := hα
    rw [AlgebraicGeometry.ComplexPoint.hodgeFiltration_eq_bot_of_lt X hq n,
      AddSubgroup.mem_bot] at hq_mem
    have hα0 : α = 0 := by
      calc α = AlgebraicGeometry.ComplexPoint.deRhamConj X n
            (AlgebraicGeometry.ComplexPoint.deRhamConj X n α) :=
        (AlgebraicGeometry.ComplexPoint.deRhamConj_involutive X n α).symm
        _ = AlgebraicGeometry.ComplexPoint.deRhamConj X n 0 := by rw [hq_mem]
        _ = 0 := map_zero _
    rw [hα0, Submodule.mem_bot]

end HodgeAtoms
