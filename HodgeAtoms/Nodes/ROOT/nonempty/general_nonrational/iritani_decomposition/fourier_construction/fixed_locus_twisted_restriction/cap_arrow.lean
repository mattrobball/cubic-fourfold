module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forgetting_witness
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness.api
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "C" => Stack.markedCurveTotalMap

set_option backward.isDefEq.respectTransparency false in
/-- A single chart identifies the marked curve over the split atlas on
ordinary restriction arrows and on the automorphisms given by labels. -/
theorem bigJFixed_cap_arrow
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
    let K := bigJFixed_label_atlas (X := X) (H := T) (Y := markedCurveStack n) (α ≫ c)

    ∃ e : ∀ x, MarkedCurveFamily.ofPointed (y x).obj.of.obj.curve ≅
      MarkedCurveSections.familyOf (n := n) (T := x.base.left) (K.obj x).fiber,
      (∀ (x z : X.val.CoGrothendieck) (h : x ⟶ z),
        let f := (yonedaGrp.obj T).singleObjSection.toFunctor.map h.base.op
        let a := (α.app ⟨v x.base⟩).toFunctor.map h.fiber ≫ (α.naturality f.toLoc).hom.toNatTrans.app z.fiber
        (e x).hom.1.left.hom ≫ C (K.map h) ≫ (e z).inv.1.left.hom =
          yoneda.map (a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y z).obj.of.obj.curve.toBase h.base.left)) ∧
      ∀ (x : X.val.CoGrothendieck) (g : x.base ⟶ T.X),
        let f : v x.base ⟶ v x.base := ⟨𝟙 _,g⟩
        let a := (α.app ⟨v x.base⟩).toFunctor.map ((X.val.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) ≫
          (α.naturality f.toLoc).hom.toNatTrans.app x.fiber
        (e x).hom.1.left.hom ≫ C (bigJFixed_label_loop x.base x.fiber g (α ≫ c)) ≫ (e x).inv.1.left.hom =
          yoneda.map (a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (y x).obj.of.obj.curve.toBase (𝟙 x.base.left)) := by
  intro v A B c α y
  unfold c
  rw [bigJFixed_forgetting_witness Y T hT n β]
  intro K
  let w := stableMapLabelledCurveForgettingWitness Y T hT n β
  obtain ⟨e,he⟩ := bigJFixed_cap_forgetting Y T hT n β
  refine ⟨fun x => e (y x), ?_, ?_⟩
  · intro x z h f a
    let u := (w.app ⟨v x.base⟩).toFunctor.map a ≫ (w.naturality f.toLoc).hom.toNatTrans.app (y z)
    have eq : K.map h = (⟨h.base.left,u⟩ : K.obj x ⟶ K.obj z) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      change ((w.app ⟨v x.base⟩).toFunctor.map ((α.app ⟨v x.base⟩).toFunctor.map h.fiber)) ≫ _ = u ≫ _
      simp [u,a,Category.assoc,f,y,v,w]
      erw [Category.id_comp, Category.comp_id]; rfl
    erw [eq, Stack.markedCurveTotalMap_def, Category.assoc]
    exact he (y x) (y z) f a
  · intro x g f a
    let u := (w.app ⟨v x.base⟩).toFunctor.map a ≫ (w.naturality f.toLoc).hom.toNatTrans.app (y x)
    have eq : bigJFixed_label_loop x.base x.fiber g (α ≫ w) =
        (⟨𝟙 _,u⟩ : K.obj x ⟶ K.obj x) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (bigJFixed_label_base _ _ _ _) ?_
      refine eq_of_heq ((bigJFixed_label_fiber x.base x.fiber g (α ≫ w)).trans ?_)
      refine HEq.trans ?_ (comp_eqToHom_heq u _).symm
      apply heq_of_eq
      simp [u,a,y,v,f,Category.assoc]
    erw [eq, Stack.markedCurveTotalMap_def, Category.assoc]
    exact he (y x) (y x) f a

end HodgeAtoms
