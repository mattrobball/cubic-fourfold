module

public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The scheme-stack comparison sends a stack cycle class to the class of the corresponding
scheme cycle. -/
theorem chowGroupSchemeStackHom_cycleClass (k : Type u) [Field k] (U : Scheme.{u})
    [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))] [IsLocallyNoetherian U]
    (n : ℤ) (α : cyclesOfDimension (schemeStack U) n) :
    chowGroupSchemeStackHom k U n (ChowGroup.cycleClass α) =
      Chow.cycleClass (cyclesSchemeStackHom U n α) := by
  simp only [chowGroupSchemeStackHom, ChowGroup.lift_cycleClass, AddMonoidHom.comp_apply]

end HodgeAtoms.Stack
