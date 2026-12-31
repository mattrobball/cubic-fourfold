module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_transport
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "C" => Stack.markedCurveTotalMap

local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the descended curve family, on split objects, is the
scheme family of the equivariant marked map. The same charts intertwine
the restrictions and the deck transformations. -/
theorem bigJFixed_cap_family
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (X : FppfSliceStack S) :
    letI := degreeStableMapProperty_isClosed Y n β
    let v := fun U : Over S => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let A := (trivialCoherentAction (yonedaGrp.obj T) X.val).action
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∀ α : A ⟶ B,
    let y := fun x : X.val.CoGrothendieck => (α.app ⟨v x.base⟩).toFunctor.obj x.fiber

    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let D := (Over.forget S).op.toPseudofunctor
    ∀ {Z : StackInGroupoids.{0}} (p : A ⟶ π.comp (D.comp Z.toSchPseudofunctor))
      (b : Z.toSchPseudofunctor ⟶ markedCurveStack n),
    (p ≫ π.whiskerLeft (D.whiskerLeft b) ≅ α ≫ c) →
    let J := bigJFixed_label_atlas p
    let F := fun x : X.val.CoGrothendieck => MarkedCurveSections.familyOf (n := n) (T := x.base.left) ((M b).obj (J.obj x)).fiber
    ∃ e : ∀ x, (F x).space.left.obj ≅ yoneda.obj (y x).obj.of.obj.curve.total,
      (∀ x, (e x).hom ≫ yoneda.map (y x).obj.of.obj.curve.toBase = (F x).space.hom.hom) ∧
      (∀ x i, ((F x).marking i).hom ≫ (e x).hom = yoneda.map ((y x).obj.of.obj.curve.marking i)) ∧
      (∀ (x z : X.val.CoGrothendieck) (h : x ⟶ z),
        let f := (yonedaGrp.obj T).singleObjSection.toFunctor.map h.base.op
        let a := (α.app ⟨v x.base⟩).toFunctor.map h.fiber ≫ (α.naturality f.toLoc).hom.toNatTrans.app z.fiber
        C ((M b).map (J.map h)) ≫ (e z).hom = (e x).hom ≫
          yoneda.map (a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y z).obj.of.obj.curve.toBase h.base.left)) ∧
      ∀ (x : X.val.CoGrothendieck) (g : x.base ⟶ T.X),
        let f : v x.base ⟶ v x.base := ⟨𝟙 _,g⟩
        let a := (α.app ⟨v x.base⟩).toFunctor.map ((X.val.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) ≫
          (α.naturality f.toLoc).hom.toNatTrans.app x.fiber
        C ((M b).map (bigJFixed_label_loop x.base x.fiber g p)) ≫ (e x).hom = (e x).hom ≫
          yoneda.map (a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y x).obj.of.obj.curve.toBase (𝟙 x.base.left)) := by

  intro v A B c α y π D Z p b cmp J F
  obtain ⟨i,hi,ordinary,loop⟩ := bigJFixed_cap_atlas cmp
  obtain ⟨l,hl,hlg⟩ := bigJFixed_cap_arrow Y T hT n β X α
  have chart (x : X.val.CoGrothendieck) := bigJFixed_cap_vertical (n := n) (T := x.base.left)
    (i x) (hi x) (y x).obj.of.obj.curve (l x)
  let e := fun x => (chart x).choose
  have he := fun x => (chart x).choose_spec.1
  refine ⟨e,fun x => (chart x).choose_spec.2.1,fun x => (chart x).choose_spec.2.2,?_,?_⟩
  · intro x z h f a
    refine bigJFixed_cap_transport (i x) (i z) _ _ (l x) (l z) _ _ (he x) (he z)
      _ _ ?_ _ (hl x z h)
    refine Eq.trans (congrArg (· ≫ (i z).hom) ?_) (ordinary x z h)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    change (b.app ⟨op x.base.left⟩).toFunctor.map ((p.app ⟨v x.base⟩).toFunctor.map h.fiber ≫
      (p.naturality f.toLoc).hom.toNatTrans.app z.fiber) ≫ (b.naturality h.base.left.op.toLoc).hom.toNatTrans.app _ =
      (((p ≫ π.whiskerLeft (D.whiskerLeft b)).app ⟨v x.base⟩).toFunctor.map h.fiber ≫ ((p ≫ π.whiskerLeft (D.whiskerLeft b)).naturality f.toLoc).hom.toNatTrans.app z.fiber) ≫ _
    simp [Category.assoc,π,D,f,v]
    erw [Category.comp_id]
    rfl
  · intro x g f a
    refine bigJFixed_cap_transport (i x) (i x) _ _ (l x) (l x) _ _ (he x) (he x)
      _ _ ?_ _ (hlg x g)
    rw [bigJFixed_label_map]
    exact loop x g

end HodgeAtoms
