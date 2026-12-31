module
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
public section
open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf tensorProduct)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Taking the value of a tensor section factors through the tensor
product of the section modules, linearly over the chart ring. -/
theorem bigJFixed_tensor_linear
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules (ringCatSheaf R)) (U : Cᵒᵖ) :
    ∃ p : TensorProduct (R.obj.obj U) (M.val.obj U) (N.val.obj U) →ₗ[R.obj.obj U]
        (tensorProduct R M N).val.obj U,
      ∀ x y, p (TensorProduct.tmul _ x y) = tensorSectionValue R M N U x y := by
  let e := TauCeti.SheafOfModules.tensorProductIso R M N
  let f := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app U
  refine ⟨{ toFun := fun x => e.inv.val.app U (f x)
            map_add' := fun x y => ?_
            map_smul' := fun r x => ?_ },fun x y =>
    (tensorSectionValue_eq_sheafification R M N U x y).symm⟩
  · exact (congrArg (e.inv.val.app U) (f.hom.map_add x y)).trans
      ((e.inv.val.app U).hom.map_add (f x) (f y))
  · exact (congrArg (e.inv.val.app U) (f.hom.map_smul r x)).trans
      ((e.inv.val.app U).hom.map_smul r (f x))
end HodgeAtoms.Stack
