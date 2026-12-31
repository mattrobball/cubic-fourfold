module
public import HodgeAtoms.Nodes.def.stack_layer.trivial_action_quotient_projection
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_induced_test.induction.slice_map
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcomp.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecomp.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
set_option quotPrecheck false
local notation "Act" X:max => trivialCoherentAction (yonedaGrp.obj G) (X).val
local notation "Ext(" X "," Y ")" a:max =>
  StackOver.ofSliceMap (X).property.1 (Y).property.1 (X).property.2 (Y).property.2 a
local notation "QuotF" X:max => stackActionQuotientSlicePresentation G X (Act X)

/-- Remove the restriction by the identity from a trivial quotient projection. -/
theorem bigJFixed_projection_descent (X : FppfSliceStack S) {d : _}
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) X X (Act X) (𝟙 _) d) :
    let P := QuotF X
    let h := stackActionQuotient_isStack G X (Act X) P.1 P.2.val P.2.property
    ∃ e : P.1 ⟶ X.val, IsTorsorQuotientCoconeEvaluationId G X X (Act X) (𝟙 _) e ∧
      trivialActionQuotientProjection G X d hd =
        StackOver.ofSliceMap h.1 X.property.1 h.2 X.property.2 e := by
  let A := Act X
  let A' := A.restrictGroup (yonedaGrp.map (𝟙 G))
  let P := stackActionQuotientSlicePresentation G X A'
  let h := stackActionQuotient_isStack G X A' P.1 P.2.val P.2.property
  have changeAction (B : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (hB : A' = B) :
      let C := fun B => StackOver.Hom (stackActionQuotient G X B)
        (StackOver.ofSlice X.val X.property.1 X.property.2)
      let Q := stackActionQuotientSlicePresentation G X B
      let k := stackActionQuotient_isStack G X B Q.1 Q.2.val Q.2.property
      ∃ e : Q.1 ⟶ X.val, HEq d e ∧
        (congrArg C hB).mp (StackOver.ofSliceMap h.1 X.property.1 h.2 X.property.2 d) =
        StackOver.ofSliceMap k.1 X.property.1 k.2 X.property.2 e := by
    subst B
    exact ⟨d, HEq.rfl, rfl⟩
  obtain ⟨e,he,eq⟩ := changeAction A (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) X.val)
  exact ⟨e,(IsTorsorQuotientCoconeEvaluationId.iff_evaluation G (A := A) he).mpr hd,eq⟩

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
/-- The trivial lift of a slice map has that map as its underlying morphism. -/
theorem bigJFixed_projection_map (X Y : FppfSliceStack S) (u : X.val ⟶ Y.val) :
    let f : (Act X).action ⟶ (Act Y).action :=
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft u
    coherentActionUnderlyingMap G X (Act X) Y (Act Y) f = Ext(X,Y) u := by
  intro f
  rw [coherentActionUnderlyingMap_eq]
  have castEq {P Q : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (p : P = X.val) (q : Q = Y.val) (s : P ⟶ Q)
      (ha : ∀ a, HEq (s.app a) (u.app a))
      (hn : ∀ {a b} (l : a ⟶ b), HEq (s.naturality l) (u.naturality l)) :
      (p ▸ q ▸ s : X.val ⟶ Y.val) = u := by
    subst P Q
    change s = u
    have he : s.app = u.app := funext fun a => eq_of_heq (ha a)
    cases s
    cases u
    dsimp at he
    subst_vars
    congr 1
    funext a b l
    exact eq_of_heq (hn l)
  exact congrArg (StackOver.ofSliceMap X.property.1 Y.property.1 X.property.2 Y.property.2)
    (castEq (Act X).restrict (Act Y).restrict
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f)
      (fun _ => HEq.rfl) (fun _ => HEq.rfl))

/-- For a map of stacks with trivial actions, the projections and the induced
map of action quotients commute up to a two-isomorphism. -/
theorem bigJFixed_projection_cell (X Y : FppfSliceStack S) (u : X.val ⟶ Y.val)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) X X (Act X) (𝟙 _) d)
    {e : _} (he : IsTorsorQuotientCoconeEvaluation (𝟙 G) Y Y (Act Y) (𝟙 _) e) :
    ∃ f : (Act X).action ⟶ (Act Y).action,
      coherentActionUnderlyingMap G X (Act X) Y (Act Y) f = Ext(X,Y) u ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((trivialActionQuotientProjection G X d hd).left.vcomp (Ext(X,Y) u).left)
        ((stackActionQuotientMap G X Y (Act X) (Act Y) f).left.vcomp
          (trivialActionQuotientProjection G Y e he).left)) := by
  let f : (Act X).action ⟶ (Act Y).action :=
    (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.whiskerLeft u
  refine ⟨f,bigJFixed_projection_map G X Y u,?_⟩
  obtain ⟨a,ha,ea⟩ := bigJFixed_projection_descent G X hd
  obtain ⟨b,hb,eb⟩ := bigJFixed_projection_descent G Y he
  rw [ea,eb]
  have left := IsTorsorQuotientCoconeEvaluationId.postcomp G (c' := f ≫ 𝟙 _) u
    ((Bicategory.leftUnitor f) ≪≫ (Bicategory.rightUnitor f).symm) ha
  have right := IsTorsorQuotientCoconeEvaluationId.precomp_sliceMap G f hb
  obtain ⟨iso,hiso⟩ := IsTorsorQuotientCoconeEvaluationId.existsIso G left right
  let P := QuotF X
  let Q := QuotF Y
  let h := stackActionQuotient_isStack G X (Act X) P.1 P.2.val P.2.property
  let k := stackActionQuotient_isStack G Y (Act Y) Q.1 Q.2.val Q.2.property
  let V : FppfSliceStack S := ⟨P.1,h⟩
  let W : FppfSliceStack S := ⟨Q.1,k⟩
  let l := stackActionQuotientSliceMap G X Y (Act X) (Act Y) f
  exact ⟨(ofSliceMap_comp_iso (X := V) (Y := X) (Z := Y) a u).some ≪≫
    (StackOver.ofSliceMap_congr h.1 Y.property.1 h.2 Y.property.2 (a ≫ u) (l ≫ b) iso hiso).some ≪≫
    (ofSliceMap_comp_iso (X := V) (Y := W) (Z := Y) l b).some.symm⟩

end HodgeAtoms.Stack
