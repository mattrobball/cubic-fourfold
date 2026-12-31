module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlasAlong

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u


/-- The stack is equivalent over `U` to the translation quotient of the dual of the conormal
differential, and the equivalence sends the given atlas to the trivial torsor chart. -/
@[blueprint "conormal_quotient_atlas"]
def isConormalQuotientAtlas {U : Scheme.{u}} {I V : QuasicoherentSheaf U}
    (d : I ⟶ V) (Q : StackOver U)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor) : Prop :=
  ∃ φ : StackOver.Hom Q (conormalTranslationQuotient d),
    isConormalQuotientAtlasAlong d Q atlas φ

end HodgeAtoms.Stack
