module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

/-- A chart of the universal curve obtained by base change retains the
relative dimension of the base chart. -/
theorem universalCurveChart_rep {F G : SchPseudofunctor.{0}}
    (π : F ⟶ G) (hF : IsGroupoidValued F) {M N : Scheme.{0}}
    (q : (schemeStack M).toSchPseudofunctor ⟶ G) (m : ℕ)
    (hq : IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) q)
    (E : Bicategory.Equivalence (schemeStack N).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1,0} π q)) :
    IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m))
      (E.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} π q)) :=
  IsRepresentableWith.comp_equivalence E
    (twoFiberProductFst_isRepresentableWith_gen π q hF hq.1 hq)

end HodgeAtoms.Stack
