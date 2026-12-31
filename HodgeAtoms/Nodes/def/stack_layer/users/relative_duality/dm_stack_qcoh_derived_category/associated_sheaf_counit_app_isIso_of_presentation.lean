module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- If the unit of the adjunction between the associated sheaf of modules functor and
evaluation at a terminal object is an isomorphism, then the counit of the adjunction at any
sheaf of modules with a global presentation is an isomorphism. -/
@[blueprint "associated_sheaf_counit_app_isIso_of_presentation"]
theorem associatedSheafAdjunction_counit_app_isIso_of_presentation
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [IsIso (associatedSheafAdjunction R hT).unit]
    {P : SheafOfModules.{v} R} (hP : Nonempty P.Presentation) :
    IsIso ((associatedSheafAdjunction R hT).counit.app P) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_associatedSheaf_iso_of_presentation R hT hP
  have hff : (associatedSheafFunctor R hT).FullyFaithful :=
    (associatedSheafAdjunction R hT).fullyFaithfulLOfIsIsoUnit
  have : (associatedSheafFunctor R hT).Faithful := hff.faithful
  have : (associatedSheafFunctor R hT).Full := hff.full
  exact Adjunction.isIso_counit_app_of_iso _ e.symm

end HodgeAtoms.Stack
