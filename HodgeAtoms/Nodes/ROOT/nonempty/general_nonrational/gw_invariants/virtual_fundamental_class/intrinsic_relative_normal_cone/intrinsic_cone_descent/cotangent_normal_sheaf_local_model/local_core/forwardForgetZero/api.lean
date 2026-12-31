module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api

public section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

theorem chartPicardRestrictedLinear_unitArrow
    {C : Type*} [Category* C] {J : GrothendieckTopology C} (q : C)
    {O : Sheaf J CommRingCat.{1}} (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat)
    (L : StructureSheafLinearPicardStack J O P) {c d : Over q} (f : c ⟶ d) :
    let L' := chartPicardRestrictedLinear q P L
    HEq ((coGrothendieckPrecomp (Over.forget q) P).map
      (Pseudofunctor.CoGrothendieck.Hom.mk (F := P.over q)
        (X := ⟨c, @MonoidalCategoryStruct.tensorUnit _ _ (L'.monoidal c).toMonoidalCategoryStruct⟩)
        (Y := ⟨d, @MonoidalCategoryStruct.tensorUnit _ _ (L'.monoidal d).toMonoidalCategoryStruct⟩) f
        (@Functor.LaxMonoidal.ε _ _ (L'.monoidal d) _ _ (L'.monoidal c)
          ((P.over q).map f.op.toLoc).toFunctor (L'.restrictionMonoidal f.op.toLoc).toLaxMonoidal)))
      (Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
        (X := ⟨c.left, @MonoidalCategoryStruct.tensorUnit _ _ (L.monoidal c.left).toMonoidalCategoryStruct⟩)
        (Y := ⟨d.left, @MonoidalCategoryStruct.tensorUnit _ _ (L.monoidal d.left).toMonoidalCategoryStruct⟩)
        ((Over.forget q).map f)
        (@Functor.LaxMonoidal.ε _ _ (L.monoidal d.left) _ _ (L.monoidal c.left)
          (P.map f.left.op.toLoc).toFunctor (L.restrictionMonoidal f.left.op.toLoc).toLaxMonoidal)) := by
  intro L'
  rw [coGrothendieckPrecomp_map]
  rfl

end HodgeAtoms.Stack.CotangentLocal
