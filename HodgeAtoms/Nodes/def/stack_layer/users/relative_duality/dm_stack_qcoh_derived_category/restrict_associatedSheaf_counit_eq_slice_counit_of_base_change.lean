module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.exists_restrict_comparison_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.counit_eq_of_slice_unit_comp

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- Let `F` be a sheaf of modules on a small ringed site with terminal object `T`, and let `V` be an
object such that `F(V)` is the base change of `F(T)` along `R(T) ⟶ R(V)`, stated by the universal
property. The restriction to the slice `C / V` of the counit of the adjunction between the associated
sheaf of modules functor and evaluation at `T` agrees, up to an isomorphism between the
restricted ambient associated sheaf and the associated sheaf of modules functor on the slice
applied to the restriction of `F` at the terminal object of the slice, with the counit of the
adjunction on the slice at `F.over V`. Neither counit need be an isomorphism. -/
@[blueprint "restrict_associatedSheaf_counit_eq_slice_counit_of_base_change"]
theorem restrict_counit_eq_slice_counit_of_base_change
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (hc : ∀ P : ModuleCat.{v} (R.obj.obj (op V)),
      Function.Bijective (fun g : F.val.obj (op V) ⟶ P =>
        F.val.map (hT.from V).op ≫
          (ModuleCat.restrictScalars (R.obj.map (hT.from V).op).hom).map g)) :
    ∃ β : (SheafOfModules.overFunctor R V).obj
        ((associatedSheafFunctor R hT).obj (F.val.obj (op T))) ≅
        (associatedSheafFunctor (R.over V) Over.mkIdTerminal.{v, v}).obj
          ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)),
      (SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F) =
        β.hom ≫
          (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).counit.app
            (F.over V) := by
  obtain ⟨β, hβ⟩ := exists_restrict_comparison_iso R hT V F hc
  exact ⟨β, counit_eq_of_slice_unit_comp R hT V F β hβ⟩

end HodgeAtoms.Stack
