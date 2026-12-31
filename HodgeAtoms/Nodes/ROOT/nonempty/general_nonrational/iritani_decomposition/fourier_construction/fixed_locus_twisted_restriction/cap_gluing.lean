module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_marked
public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "C" => Stack.markedCurveTotalMap

local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false in

/-- A surviving marked line on the quotient agrees with its line on the
piece when the gluing commutes with the underlying arrows and labels. -/
theorem bigJFixed_cap_gluing
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Y₂ : SmoothProjectiveComplexVariety) [ModObj T.X Y₂.over] (m : ℕ)
    (β₂ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y₂.over))
    (X : FppfSliceStack S) :
    letI := degreeStableMapProperty_isClosed Y n β
    let v := fun U : Over S => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let A := (trivialCoherentAction (yonedaGrp.obj T) X.val).action
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
    ∀ α : A ⟶ B,
    let y := fun x : X.val.CoGrothendieck => (α.app ⟨v x.base⟩).toFunctor.obj x.fiber
    letI := degreeStableMapProperty_isClosed Y₂ m β₂
    let B₂ := (degreeStableMapCoherentAction Y₂ T hT m β₂).action
    let c₂ := (stableMapLabelledCurveForgetting Y₂ T hT m β₂).choose
    ∀ α₂ : A ⟶ B₂,
    let y₂ := fun x : X.val.CoGrothendieck => (α₂.app ⟨v x.base⟩).toFunctor.obj x.fiber
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let D := (Over.forget S).op.toPseudofunctor
    ∀ {Z : StackInGroupoids.{0}} (p : A ⟶ π.comp (D.comp Z.toSchPseudofunctor))

      (a : Z.toSchPseudofunctor ⟶ markedCurveStack n)
      (b : Z.toSchPseudofunctor ⟶ markedCurveStack m)
      (i : Fin n) (j : Fin m) {L₁ L₂ : StackFiniteLocallyFreeModule Z},
    IsMarkedCotangentRepresentationAlong i a L₁ →
    IsMarkedCotangentRepresentationAlong j b L₂ →
    (p ≫ π.whiskerLeft (D.whiskerLeft a) ≅ α ≫ c) →
    (p ≫ π.whiskerLeft (D.whiskerLeft b) ≅ α₂ ≫ c₂) →
    let J := bigJFixed_label_atlas p
    (∀ x : Z.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : X.val.CoGrothendieck) (f : J.obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base) →
    (∀ x z (u : J.obj x ⟶ J.obj z), ∃ (g : x.base ⟶ T.X) (f : x ⟶ z),
      u = bigJFixed_label_loop x.base x.fiber g p ≫ J.map f) →
    let P := fun x => (y x).obj.of.obj.curve
    let r := fun (x z : X.val.CoGrothendieck) (h : x ⟶ z) =>
        let f := (yonedaGrp.obj T).singleObjSection.toFunctor.map h.base.op
        let a := (α.app ⟨v x.base⟩).toFunctor.map h.fiber ≫ (α.naturality f.toLoc).hom.toNatTrans.app z.fiber
        a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (P z).toBase h.base.left
    let φ := fun (x : X.val.CoGrothendieck) (g : x.base ⟶ T.X) =>
        let f : v x.base ⟶ v x.base := ⟨𝟙 _,g⟩
        let a := (α.app ⟨v x.base⟩).toFunctor.map ((X.val.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) ≫
          (α.naturality f.toLoc).hom.toNatTrans.app x.fiber
        a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (P x).toBase (𝟙 x.base.left)
    let Q := fun x => (y₂ x).obj.of.obj.curve
    let r₂ := fun (x z : X.val.CoGrothendieck) (h : x ⟶ z) =>
        let f := (yonedaGrp.obj T).singleObjSection.toFunctor.map h.base.op
        let a := (α₂.app ⟨v x.base⟩).toFunctor.map h.fiber ≫ (α₂.naturality f.toLoc).hom.toNatTrans.app z.fiber
        a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (Q z).toBase h.base.left
    let φ₂ := fun (x : X.val.CoGrothendieck) (g : x.base ⟶ T.X) =>
        let f : v x.base ⟶ v x.base := ⟨𝟙 _,g⟩
        let a := (α₂.app ⟨v x.base⟩).toFunctor.map ((X.val.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) ≫
          (α₂.naturality f.toLoc).hom.toNatTrans.app x.fiber
        a.hom.iso.hom.hom.curve.hom ≫ pullback.fst (Q x).toBase (𝟙 x.base.left)
    ∀ h : ∀ x, (P x).total ⟶ (Q x).total,
    (∀ x, Mono (h x)) →
    (∀ x, h x ≫ (Q x).toBase = (P x).toBase) →
    (∀ x, (P x).marking i ≫ h x = (Q x).marking j) →
    (∀ x (T : Scheme.{0}) (z : x.base.left ⟶ T) [Surjective z] (v : T ⟶ (Q x).total),
      z ≫ v = (P x).marking i ≫ h x → ∃ w : T ⟶ (P x).total, w ≫ h x = v) →

    (∀ x z (f : x ⟶ z), h x ≫ r₂ x z f = r x z f ≫ h z) →
    (∀ x g, h x ≫ φ₂ x g = φ x g ≫ h x) →
    Nonempty (L₂.carrier ≅ L₁.carrier) := by
  intro v A B c α y B₂ c₂ α₂ y₂ π D Z p a b i j L₁ L₂ h₁ h₂ ca cb J cover factor
    P r φ Q r₂ φ₂ h mono base mark lift ordinary deck
  obtain ⟨e,ep,em,er,eg⟩ := bigJFixed_cap_family Y T hT n β X α p a ca
  obtain ⟨d,dp,dm,dr,dg⟩ := bigJFixed_cap_family Y₂ T hT m β₂ X α₂ p b cb
  refine bigJFixed_cap_marked p i j a b h₁ h₂ cover P Q e d h ep dp (fun x => em x i) (fun x => dm x j)
    mono base mark lift ?_
  intro x z u
  obtain ⟨g,f,rfl⟩ := factor x z u
  refine ⟨φ x g ≫ r x z f, φ₂ x g ≫ r₂ x z f, ?_, ?_, ?_⟩
  · rw [← Category.assoc, deck, Category.assoc, ordinary, Category.assoc]
    exact (Category.assoc (φ x g) (r x z f) (h z)).symm
  · erw [Functor.map_comp, Stack.markedCurveTotalMap_comp, Category.assoc, er, ← Category.assoc,
      eg, Category.assoc, yoneda.map_comp]
  · erw [Functor.map_comp, Stack.markedCurveTotalMap_comp, Category.assoc, dr, ← Category.assoc,
      dg, Category.assoc, yoneda.map_comp]

end HodgeAtoms
