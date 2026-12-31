module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_counit_app_isIso_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.restrict_associatedSheaf_counit_eq_slice_counit_of_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- On a small ringed site with a terminal object `T`, let `V` be an object such that the unit of
the associated sheaf adjunction on the slice over `V` is an isomorphism. If the restriction of a
sheaf of modules `F` to `V` has a global presentation and `F(V)` is the base change of `F(T)`
along `R(T) ⟶ R(V)` (stated by the universal property: every `R(T)`-linear map `F(T) ⟶ P` into an
`R(V)`-module `P` extends uniquely to an `R(V)`-linear map `F(V) ⟶ P`), then the counit of the associated sheaf adjunction
at `F` is an isomorphism after restriction to `V`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.counit_over_iso_of_base_change"]
theorem isIso_counit_over_of_baseChange {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [IsIso (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).unit]
    (F : SheafOfModules.{v} R) (hFV : Nonempty (F.over V).Presentation)
    (hc : ∀ P : ModuleCat.{v} (R.obj.obj (op V)),
      Function.Bijective (fun g : F.val.obj (op V) ⟶ P =>
        F.val.map (hT.from V).op ≫
          (ModuleCat.restrictScalars (R.obj.map (hT.from V).op).hom).map g)) :
    IsIso (((associatedSheafAdjunction R hT).counit.app F).over V) := by
  obtain ⟨β, hβ⟩ := restrict_counit_eq_slice_counit_of_base_change R hT V F hc
  have hγ : IsIso
      ((associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).counit.app (F.over V)) :=
    associatedSheafAdjunction_counit_app_isIso_of_presentation (R.over V) Over.mkIdTerminal.{v, v}
      hFV
  show IsIso ((SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F))
  rw [hβ]
  exact (isIso_comp_left_iff β.hom _).mpr hγ

end HodgeAtoms.Stack
