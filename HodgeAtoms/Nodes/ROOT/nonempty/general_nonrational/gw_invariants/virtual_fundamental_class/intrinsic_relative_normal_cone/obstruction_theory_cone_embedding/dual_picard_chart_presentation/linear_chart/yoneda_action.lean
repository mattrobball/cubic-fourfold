module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.action_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_yoneda

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
namespace HodgeAtoms.Cones

/-- A point of the pullback lifts to a morphism of actions if the map
representing it with its prescribed projection admits an action structure. -/
theorem chartActionLiftOfYoneda {S C W : Scheme.{0}} {E X : StackInGroupoids.{0}}
    {π : E.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pY : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X E π p)
    (u : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : C ⟶ W)
    (B : PointedContractingA1Action (schemeStack W) (schemeStack C) (schemeStackMap g) pY)
    (r : E.toSchPseudofunctor.obj ⟨op C⟩)
    (ξ : (π.app ⟨op C⟩).toFunctor.obj r ≅ (u.app ⟨op C⟩).toFunctor.obj ⟨⟨g⟩⟩) :
    let Z := TauCeti.Stack.twoFiberProduct.{1, 0} π u
    let z : Z.obj ⟨op C⟩ := ⟨r, ⟨⟨g⟩⟩, ξ⟩
    let v : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor := schemeStackMap g
    (∀ (q : (schemeStack C).toSchPseudofunctor ⟶ E.toSchPseudofunctor)
      (o : q ≫ π ≅ v ≫ u),
      let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u q v o
      (z ≅ (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩) →
      ∃ R : ActionMorphismOver A u B, R.q = q ∧ HEq R.over o) →
    ∃ R : ActionMorphismOver A u B,
      let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u R.q v R.over
      Nonempty (z ≅ (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩) := by
  intro Z z v h
  obtain ⟨q, o, ⟨k⟩⟩ := chartMarkedYonedaLift π u g r ξ
  obtain ⟨R, he, ho⟩ := h q o k
  subst q
  have := eq_of_heq ho
  subst o
  exact ⟨R, ⟨k⟩⟩

end HodgeAtoms.Cones
