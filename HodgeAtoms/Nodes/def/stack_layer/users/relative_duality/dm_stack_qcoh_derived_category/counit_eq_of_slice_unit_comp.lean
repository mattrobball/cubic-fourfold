module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules

public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- If an isomorphism `β` between the restricted ambient associated sheaf and the slice
associated sheaf of the sections at the terminal object satisfies the single equation that the
slice unit followed by the evaluation of `β.inv` and of the restricted counit is the identity at
the terminal section module, then the restricted counit factors through `β`.

This is the abstract step: by the hom-equivalence of the slice associated sheaf adjunction, the
counit is the mate of the identity, so the equation at the terminal module identifies the mates of
the two maps and hence the maps themselves. -/
theorem counit_eq_of_slice_unit_comp
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (V : C)
    [HasSheafify (J.over V) AddCommGrpCat.{v}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{v}]
    (F : SheafOfModules.{v} R)
    (β : (SheafOfModules.overFunctor R V).obj
        ((associatedSheafFunctor R hT).obj (F.val.obj (op T))) ≅
        (associatedSheafFunctor (R.over V) Over.mkIdTerminal.{v, v}).obj
          ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)))
    (hβ : (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).unit.app
          ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V)) ≫
        (SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).map
          (β.inv ≫ (SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F)) =
        𝟙 ((SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))).obj (F.over V))) :
    (SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F) =
      β.hom ≫ (associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}).counit.app (F.over V) := by
  let adj' := associatedSheafAdjunction (R.over V) Over.mkIdTerminal.{v, v}
  let E' := SheafOfModules.evaluation (R.over V) (op (Over.mk (𝟙 V)))
  let g : (SheafOfModules.overFunctor R V).obj
      ((associatedSheafFunctor R hT).obj (F.val.obj (op T))) ⟶
      (SheafOfModules.overFunctor R V).obj F :=
    (SheafOfModules.overFunctor R V).map ((associatedSheafAdjunction R hT).counit.app F)
  have h1 : β.inv ≫ g = adj'.counit.app (F.over V) := by
    refine (adj'.homEquiv (E'.obj (F.over V)) (F.over V)).injective ?_
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    rw [show adj'.unit.app (E'.obj (F.over V)) ≫ E'.map (β.inv ≫ g) = 𝟙 (E'.obj (F.over V)) from hβ]
    exact (adj'.right_triangle_components (F.over V)).symm
  have h2 : β.hom ≫ (β.inv ≫ g) = g := Iso.hom_inv_id_assoc β g
  calc g = β.hom ≫ (β.inv ≫ g) := h2.symm
    _ = β.hom ≫ adj'.counit.app (F.over V) := by rw [h1]

end HodgeAtoms.Stack
