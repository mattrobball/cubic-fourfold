module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack_public.NormalConeFactors_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack


namespace RelativeConeChartQuotientPresentation

variable {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {c : RelativeConeEmbeddingChart p} (P : RelativeConeChartQuotientPresentation c)

/-- The sheaf of ambient tangent vectors along the chart. -/
def tangent : Sheaf (Scheme.fppfTopology.over c.U) AddCommGrpCat.{0} :=
  ⟨_, P.tangentSheaf⟩

/-- The linear-form sheaf containing the degree-one image of the cone. -/
def degreeOne : Sheaf (Scheme.fppfTopology.over c.U) AddCommGrpCat.{0} :=
  ⟨_, P.conormalSheafCondition⟩

/-- The translation action is induced by the dual conormal differential. -/
def translation : P.tangent ⟶ P.degreeOne :=
  let d : (⟨_, P.conormalQuasicoherent⟩ : QuasicoherentSheaf c.U) ⟶ P.tangentDual :=
    ⟨P.differential⟩
  ⟨(linearFunctionalsPresheaf c.U).map (Quiver.Hom.op d)⟩

/-- The degree-one cone map of the chart in the linear-functionals presentation. -/
@[no_expose] def conePoint (T : Over c.U)
    (z : T ⟶ (letI := c.isClosedImmersion; Over.mk c.i.normalConeToBase : Over c.U)) :
    P.degreeOne.obj.obj (op T) :=
  letI := c.isClosedImmersion
  let zN := z ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
  relativeSpecSymmetricAlgebraHomAddEquiv c.i.conormal T zN

/-- The full substack of the abelian quotient for `P.translation` consisting of
objects whose map to `P.degreeOne` factors through the normal cone by
`P.conePoint`. -/
def quotient : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1} :=
  letI := c.isClosedImmersion
  normalConeQuotientSubstack (Scheme.fppfTopology.over c.U)
    P.tangent P.degreeOne P.translation (yoneda.obj ((Over.mk c.i.normalConeToBase))) P.conePoint

/-- The ordinary closed cone quotient inclusion in the abelian quotient. -/
@[no_expose] def inclusion : P.quotient ⟶
    abelianQuotientStack (Scheme.fppfTopology.over c.U) P.tangent P.degreeOne P.translation :=
  letI := c.isClosedImmersion
  let property := normalConeObjectProperty (Scheme.fppfTopology.over c.U)
    P.tangent P.degreeOne P.translation (yoneda.obj ((Over.mk c.i.normalConeToBase))) P.conePoint
  letI : property.IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx m =>
      (normalConeObjectProperty_prop (Scheme.fppfTopology.over c.U)
        P.tangent P.degreeOne P.translation (yoneda.obj ((Over.mk c.i.normalConeToBase)))
        P.conePoint _ _).mpr
        (NormalConeFactors_pullback (Scheme.fppfTopology.over c.U)
          P.tangent P.degreeOne P.translation (yoneda.obj ((Over.mk c.i.normalConeToBase)))
          P.conePoint m.as.unop x
          ((normalConeObjectProperty_prop (Scheme.fppfTopology.over c.U)
            P.tangent P.degreeOne P.translation (yoneda.obj ((Over.mk c.i.normalConeToBase)))
            P.conePoint _ _).mp hx))⟩
  property.ι

end RelativeConeChartQuotientPresentation






end HodgeAtoms.Stack
