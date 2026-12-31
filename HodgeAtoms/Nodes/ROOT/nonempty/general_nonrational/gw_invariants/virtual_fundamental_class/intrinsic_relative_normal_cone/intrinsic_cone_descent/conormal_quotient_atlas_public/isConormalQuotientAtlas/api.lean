module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas

public section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism to the translation quotient along which the atlas is the trivial torsor chart
shows that the atlas is a conormal quotient atlas. -/
@[blueprint "HodgeAtoms.Stack.isConormalQuotientAtlas_intro"]
theorem isConormalQuotientAtlas_intro {U : Scheme.{u}} {I V : QuasicoherentSheaf U}
    (d : I ⟶ V) (Q : StackOver U)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor)
    (φ : StackOver.Hom Q (conormalTranslationQuotient d))
    (h : isConormalQuotientAtlasAlong d Q atlas φ) :
    isConormalQuotientAtlas d Q atlas := by
  exact ⟨φ, h⟩

end HodgeAtoms.Stack
