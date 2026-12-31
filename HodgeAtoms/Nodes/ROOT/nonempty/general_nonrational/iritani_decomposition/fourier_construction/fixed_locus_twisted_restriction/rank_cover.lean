module
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Invertible

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Rank-one local generators yield frames on a cover, also after
transporting coefficients along a structure sheaf comparison. -/
theorem bigJFixed_rank_cover {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R S : Sheaf J RingCat.{u}} (e : R ≅ S) (M : SheafOfModules S)
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (q : M.LocalGeneratorsData.{u}) [q.IsLocallyFreeData]
    (hq : ∀ i, Nonempty ((q.generators i).I ≃ Fin 1)) :
    let N := (SheafOfModules.restrictScalars e.hom).obj M
    ∀ i, ∃ m : N.val.obj (op (q.X i)), ∀ (V : C) (f : V ⟶ q.X i),
      Function.Bijective (fun r : R.obj.obj (op V) => r • N.val.restrictₛₗ f.op m) := by
  intro N i
  letI := (hq i).some.unique
  let a : SheafOfModules.unit (S.over (q.X i)) ≅ M.over (q.X i) :=
    (Stacks.SheafOfModules.Invertible.freeUniqueIso (q.generators i).I).symm ≪≫
      asIso (q.generators i).π
  refine ⟨a.hom.val.app (op (Over.mk (𝟙 (q.X i))))
    (1 : (S.over (q.X i)).obj.obj (op (Over.mk (𝟙 (q.X i))))), ?_⟩
  intro V f
  have hb := frame_generator_bijective S M (q.X i) a V f
  have he := ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op V))
  exact hb.comp he
end HodgeAtoms.Stack
