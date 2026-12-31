module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory strongTransCategory
set_option backward.isDefEq.respectTransparency false

/-- The first projection of a scheme chart for the universal curve has the
structure map induced by the chart of the base. -/
theorem universalCurveChart_base {S M N : Scheme.{0}} {B C : StackOver S}
    (π : StackInGroupoids.Hom C.X B.X) (hπ : π.vcomp B.toBase = C.toBase)
    (q : StackInGroupoids.Hom (schemeStack M) B.X) (s : M ⟶ S)
    (hq : homOfStrongTrans (q.vcomp B.toBase) = yoneda.map s)
    (E : Bicategory.Equivalence (schemeStack N).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1,0} π q)) (r : N ⟶ M)
    (e : E.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} π q) ≅ schemeStackMap r) :
    homOfStrongTrans ((E.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1,0} π q)).vcomp
      C.toBase) = yoneda.map (r ≫ s) := by
  rw [← hπ]
  ext b x
  let a : (schemeStack N).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨x⟩⟩
  let c : CategoricalPullback (π.app ⟨b⟩).toFunctor (q.app ⟨b⟩).toFunctor :=
    (E.hom.app ⟨b⟩).toFunctor.obj a
  have hc : c.snd ⟶ ((schemeStackMap r).app ⟨b⟩).toFunctor.obj a :=
    (e.hom.as.app ⟨b⟩).toNatTrans.app a
  have hr : c.snd.down.as = x ≫ r := by
    have v := Pseudofunctor.ofPresheaf.eq_of_hom hc
    rw [schemeStackMap_def] at v
    exact v
  have h := Pseudofunctor.ofPresheaf.eq_of_hom
    ((B.toBase.app ⟨b⟩).toFunctor.map c.iso.hom)
  refine h.trans ?_
  change (homOfStrongTrans (q.vcomp B.toBase)).app b c.snd.down.as = x ≫ r ≫ s
  rw [hq, hr]
  exact Category.assoc x r s

end HodgeAtoms.Stack
