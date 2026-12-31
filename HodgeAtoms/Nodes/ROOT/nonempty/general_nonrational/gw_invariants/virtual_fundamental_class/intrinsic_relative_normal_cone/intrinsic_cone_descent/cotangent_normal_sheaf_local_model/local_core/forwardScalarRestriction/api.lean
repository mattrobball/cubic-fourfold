module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

universe u

namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The restriction equation for a scalar comparison, stated along a total arrow. -/
theorem normalScalarRestrictionEquation_iff
    {Base : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {XtoBase : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (action : HodgeAtoms.Cones.PointedContractingA1Action X N π XtoBase)
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {O : Sheaf J CommRingCat.{1}}
    {Pflat : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (linearFlat : StructureSheafLinearPicardStack J O Pflat)
    (normalModel : N.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck)
    (normalScalar : ∀ (z : N.toSchPseudofunctor.CoGrothendieck), Γ(z.base, ⊤) →
      O.obj.obj (op (normalModel.obj z).base))
    (normalScalarCmp : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      let y := normalModel.obj z
      normalModel.obj ⟨z.base, (action.m z.base s).obj z.fiber⟩ ≅
        ⟨y.base, (linearFlat.scalar y.base (normalScalar z s)).obj y.fiber⟩) :
    normalScalarRestrictionEquation action linearFlat normalModel normalScalar normalScalarCmp ↔
  (∀ {z w : N.toSchPseudofunctor.CoGrothendieck} (f : z ⟶ w) (s : Γ(w.base, ⊤)),
    let s' := f.base.appTop s
    let e := normalModel.map f
    ∃ hRes : normalScalar z s' = O.obj.map e.base.op (normalScalar w s),
      normalModel.map (normalActionScaledArrow action f s) ≫ (normalScalarCmp w s).hom =
        (normalScalarCmp z s').hom ≫
          normalPicardScaledArrowFrom linearFlat e (normalScalar w s) (normalScalar z s') hRes) := Iff.rfl

end HodgeAtoms.Stack.CotangentLocal
