module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.tangent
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







end RelativeConeChartQuotientPresentation

/-- A pseudofunctor is the relative cone chart quotient for the specified
algebraicity proof and smooth atlas when it is the quotient pseudofunctor
`P.quotient` constructed from a matching presentation `P` and is an fppf stack. -/
def IsRelativeConeChartQuotient
    {S X : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {p : StackInGroupoids.Hom X S} (c : RelativeConeEmbeddingChart p)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (Q : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) : Prop :=
  (∃ P : RelativeConeChartQuotientPresentation c,
    P.algebraicBase = hS ∧ P.smoothAtlas = a ∧ Q = P.quotient) ∧
  Q.IsStack (Scheme.fppfTopology.over c.U)





end HodgeAtoms.Stack
