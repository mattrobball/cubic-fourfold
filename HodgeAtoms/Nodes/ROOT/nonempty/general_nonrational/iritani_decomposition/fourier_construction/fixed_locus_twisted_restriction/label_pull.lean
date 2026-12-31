module

public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.formula.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_total

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The arrow which a transformation attaches to an arrow into a restriction does not change when
the source and the target are replaced by equal pseudofunctors. -/
theorem bigJFixed_arrow_congr {C : Type*} [Bicategory C] {F G F' G' : C ⥤ᵖ Cat.{0, 1}}
    (hF : F' = F) (hG : G' = G) (l : F ⟶ G) (m : F' ⟶ G') (h : l ≍ m) {a b : C} (t : a ⟶ b)
    {x : F.obj b} {z : F.obj a} {x' : F'.obj b} {z' : F'.obj a} (hx : x ≍ x') (hz : z ≍ z')
    (u : x ⟶ (F.map t).toFunctor.obj z) (u' : x' ⟶ (F'.map t).toFunctor.obj z') (hu : u ≍ u') :
    (l.app a).toFunctor.obj z ≍ (m.app a).toFunctor.obj z' ∧
    (l.app b).toFunctor.obj x ≍ (m.app b).toFunctor.obj x' ∧
    (l.app b).toFunctor.map u ≫ (l.naturality t).hom.toNatTrans.app z ≍
      (m.app b).toFunctor.map u' ≫ (m.naturality t).hom.toNatTrans.app z' ∧
    (G.map t).toFunctor.obj ((l.app a).toFunctor.obj z) ≍
      (G'.map t).toFunctor.obj ((m.app a).toFunctor.obj z') := by
  subst hF hG
  cases h
  cases hx
  cases hz
  cases hu
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

section Restrict

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{0}}
  (A : TargetPresheafAction sY 𝒢) (n : ℕ)
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (hP : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
    P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false
local notation "q[" U "]" => 𝒢.singleObjSection.toFunctor.obj (op U)

/-- Forgetting the labels of a transformation from a trivial action to the action on marked maps, the
map of total curves over an arrow of points is the curve map given by the unit label. -/
theorem bigJFixed_label_restrict {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (α : (trivialCoherentAction 𝒢 F).action ⟶ (restrictMarkedMapCoherentAction A n P hP).action)
    (l : F ⟶ P.fullsubcategory)
    (hl : l ≍ 𝒢.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
    {x z : F.CoGrothendieck} (h : x ⟶ z) :
    let B := (restrictMarkedMapCoherentAction A n P hP).action
    let y := fun (U : Over S) (x : F.obj ⟨op U⟩) => (α.app ⟨q[U]⟩).toFunctor.obj x
    let t : q[z.base] ⟶ q[x.base] := 𝒢.singleObjSection.toFunctor.map h.base.op
    let a : y x.base x.fiber ⟶ (B.map t.toLoc).toFunctor.obj (y z.base z.fiber) :=
      (α.app ⟨q[x.base]⟩).toFunctor.map h.fiber ≫
        (α.naturality t.toLoc).hom.toNatTrans.app z.fiber
    markedMapTotalCurveMap P ((Pseudofunctor.CoGrothendieck.map l).map h) ≍
      a.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (y z.base z.fiber).obj.of.obj.curve.toBase h.base.left := by
  intro B y t a
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bigJFixed_arrow_congr (trivialCoherentAction 𝒢 F).restrict
    (restrictMarkedMapCoherentAction A n P hP).restrict l
    (𝒢.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) hl h.base.op.toLoc
    (x := x.fiber) (z := z.fiber) (x' := x.fiber) (z' := z.fiber) HEq.rfl HEq.rfl h.fiber h.fiber
    HEq.rfl
  have cur : ∀ {v v' o o' : P.fullsubcategory.obj ⟨op x.base⟩} (m : v ⟶ o) (m' : v' ⟶ o')
      (_ : v = v') (_ : o = o') (_ : m ≍ m'),
      m.hom.iso.hom.hom.curve.hom ≍ m'.hom.iso.hom.hom.curve.hom := by
    intro v v' o o' m m' hv ho hm
    subst hv ho
    cases hm
    exact HEq.rfl
  have key : ∀ {v : P.fullsubcategory.obj ⟨op x.base⟩} {w : P.fullsubcategory.obj ⟨op z.base⟩}
      (m : v ⟶ (P.fullsubcategory.map h.base.op.toLoc).toFunctor.obj w) (_ : v = y x.base x.fiber)
      (_ : w = y z.base z.fiber) (_ : m ≍ a)
      (_ : (P.fullsubcategory.map h.base.op.toLoc).toFunctor.obj w ≍
        (B.map t.toLoc).toFunctor.obj (y z.base z.fiber)),
      m.hom.iso.hom.hom.curve.hom ≫ pullback.fst w.obj.of.obj.curve.toBase h.base.left ≍
        a.hom.iso.hom.hom.curve.hom ≫
          pullback.fst (y z.base z.fiber).obj.of.obj.curve.toBase h.base.left := by
    intro v w m hv hw hm ho
    subst hv hw
    exact heq_of_eq (congrArg
      (· ≫ pullback.fst (y z.base z.fiber).obj.of.obj.curve.toBase h.base.left)
      (eq_of_heq (cur m a rfl (eq_of_heq ho) hm)))
  exact (heq_of_eq (markedMapTotalCurveMap_eq P _)).trans
    (key _ (eq_of_heq h₂) (eq_of_heq h₁) h₃ h₄)

end Restrict

local notation "S" => Spec (CommRingCat.of ℂ)

set_option quotPrecheck false in
local notation "v[" T ", " U "]" => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)

/-- Moving the target of a stable map of fixed degree by a point of the torus gives a stable map of the
same degree. -/
theorem bigJFixed_label_property (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) (ξ : MarkedMapObject Y.over.hom U.hom n)
    (hξ : (degreeStableMapProperty Y n β).prop ⟨op U⟩ ξ) :
    (degreeStableMapProperty Y n β).prop ⟨op U⟩
      ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj ξ) :=
  degreeStableMapProperty_intro (Y := Y) (n := n) (β := β)
    (torus_postcomp_preserves_degree Y T hT n β U g ξ
      (degreeStableMapProperty_degree (Y := Y) (n := n) (β := β) hξ))
    ((isStableMap_postcomp_iff ξ.of.obj ((TargetPresheafAction.ofModObj T Y.over).act U g).hom
      ((TargetPresheafAction.ofModObj T Y.over).act_snd U g)).2
        (degreeStableMapProperty_stable (Y := Y) (n := n) (β := β) hξ))

/-- For a transformation from a trivial torus action to the action on stable maps, the pointed curve
map given by a label is natural in the points, and the unit label gives the identity. -/
theorem bigJFixed_label_pull (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    ∀ {X : FppfSliceStack S} (α : (trivialCoherentAction (yonedaGrp.obj T) X.val).action ⟶ B),
    let y := fun (U : Over S) (x : X.val.obj ⟨op U⟩) => (α.app ⟨v[T, U]⟩).toFunctor.obj x
    let φ := fun (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ T.X) =>
      let b : v[T, U] ⟶ v[T, U] := ⟨𝟙 _, g⟩
      let a : y U x ⟶ (B.map b.toLoc).toFunctor.obj (y U x) :=
        (α.app ⟨v[T, U]⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
          (α.naturality b.toLoc).hom.toNatTrans.app x
      a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y U x).obj.of.obj.curve.toBase (𝟙 U.left)
    let r := fun {x z : X.val.CoGrothendieck} (h : x ⟶ z) =>
      let t : v[T, z.base] ⟶ v[T, x.base] := (yonedaGrp.obj T).singleObjSection.toFunctor.map h.base.op
      let a : y x.base x.fiber ⟶ (B.map t.toLoc).toFunctor.obj (y z.base z.fiber) :=
        (α.app ⟨v[T, x.base]⟩).toFunctor.map h.fiber ≫
          (α.naturality t.toLoc).hom.toNatTrans.app z.fiber
      a.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (y z.base z.fiber).obj.of.obj.curve.toBase h.base.left
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩), φ U x 1 = 𝟙 _) ∧
      ∀ {x z : X.val.CoGrothendieck} (h : x ⟶ z) (g : z.base ⟶ T.X),
        φ x.base x.fiber (h.base ≫ g) ≫ r h = r h ≫ φ z.base z.fiber g := by
  let := degreeStableMapProperty_isClosed Y n β
  intro B X α
  exact bigJFixed_label_total _ n (degreeStableMapProperty Y n β)
    (bigJFixed_label_property Y T hT n β) α

end HodgeAtoms
