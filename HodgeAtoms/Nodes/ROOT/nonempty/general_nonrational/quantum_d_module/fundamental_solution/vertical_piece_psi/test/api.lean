module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.associated_diagram
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed


attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget actionQuotientUnderlyingTestMarking
/-- The quotient classifier is presented by the evaluated source curves, for
any chosen sections, with the transition maps specified by the evaluation square. -/
def VerticalLabelledCurves (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over)) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP
    ((stackActionQuotient T1 X act).X.toSchPseudofunctor ⟶ markedCurveStack n) → Prop := by
  intro P A hP hX X act a
  exact
    let Q := quotientSlice (T1).X (Over.mk (𝟙 S))
    let Y := stackActionQuotientSlicePresentation T1 X act
    ∀ {D : Type 1} [Category.{0} D]
      (I : D ⥤ (stackActionQuotient T1 X act).X.toSchPseudofunctor.CoGrothendieck),
    let V := I ⋙ sliceExtensionTotalComparison Y.1 ⋙ Y.2.val.functor
    let B := (V ⋙ forget _) ⋙ forget Q
    let χ := Functor.isoWhiskerLeft I (actionQuotientUnderlyingTestMarking T1 X act).val
    ∀ (s : ∀ x, (V.obj x).base.base ⟶ ((torsorTotalSpace T1).obj (V.obj x).base).X)
      (_hs : ∀ x, s x ≫ (V.obj x).base.fiber.π = 𝟙 _),
    let L := (yonedaGrp.obj T1).singleObjSection.toFunctor
    ∀ m : ∀ x, P.fullsubcategory.obj ⟨op (B.obj x)⟩,
      let Z (x : D) : LabelledTotal act.action :=
        ⟨op (L.obj (op (B.obj x))), m x⟩
      ∀ c : ∀ {x y}, (x ⟶ y) → (Z x ⟶ Z y),
      (letI : ∀ b, IsGroupoid (act.action.obj b) := fun b => action_fiber_isGroupoid act hX.1 b.as
       let T := grothSectionFunctor act.action (unopUnop _)
       ∃ e : ∀ x, T.obj (op (Z x)) = (V.obj x).fiber.val.obj (unitLabel (s x)),
         ∀ {a b : D} (f : a ⟶ b), let k := V.map f
           ∃ δ : unitLabel (s b) ⟶
             (schemeActionLabelsMap T1 ((torsorTotalSpace T1).map k.base)).obj (unitLabel (s a)),
             T.map (c f).op ≫ eqToHom (e a) ≫ (Functor.Fiber.fiberInclusion.map k.fiber).app
               (unitLabel (s a)) = eqToHom (e b) ≫ (V.obj b).fiber.val.map δ) →
        VerticalCurveModel (I ⋙ map a) (B := fun x => (B.obj x).left)
          (fun x => (m x).obj.of.obj.curve)
          (fun g => markedLabelCurve T1 W.over A n P hP (c g)) χ.hom.app

/-- Change from the composite of total functors to the total functor of a composite. -/
theorem verticalCurveModel_comp {D : Type*} [Category* D] {n : ℕ}
    {M N : SchPseudofunctor.{0}} (I : D ⥤ M.CoGrothendieck)
    (p : M ⟶ N) (a : N ⟶ markedCurveStack n)
    {B : D → Scheme.{0}} (C : ∀ x, PointedPrestableFamily (B x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (b : ∀ x, B x ⟶ (I.obj x).base)
    (h : VerticalCurveModel ((I ⋙ map p) ⋙ map a) C u b) :
    VerticalCurveModel (I ⋙ map (p ≫ a)) C u b := by
  obtain ⟨e, he, hm, hn⟩ := (VerticalCurveModel_iff _ _ _ _).mp h
  refine (VerticalCurveModel_iff _ _ _ _).mpr ⟨e, he, hm, ?_⟩
  intro x y g
  have hc := (Pseudofunctor.CoGrothendieck.mapCompIso p a).hom.naturality (I.map g)
  change (map (p ≫ a)).map (I.map g) ≫ 𝟙 _ =
    𝟙 _ ≫ (map a).map ((map p).map (I.map g)) at hc
  rw [Category.comp_id, Category.id_comp] at hc
  exact (hn g).trans (congrArg (fun k => (e x).hom ≫ Stack.markedCurveTotalMap k) hc.symm)

/-- Labelled source curves on a principal chart, including recovery upstairs. -/
def VerticalSectionWitness (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    {U B₀ : Over S} [ModObj (T1).X U] (π : U ⟶ B₀)
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left) (H : M ⟶ markedCurveStack n)
    (p : C ⟶ sliceExtension (degreeStableMapProperty W n b).fullsubcategory) : Prop :=
    let J := inducedFunctor (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    let L := (yonedaGrp.obj T1).singleObjSection.toFunctor
    let FX := map p ⋙ sliceExtensionTotalComparison P.fullsubcategory
    ∃ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (B : InducedCategory _ (map z).obj ⥤ Over S)
      (χ : B ⋙ Over.forget S ≅ J ⋙ forget M)
      (v : ∀ x, B.obj x ⟶ U)
      (m : ∀ x, P.fullsubcategory.obj ⟨op (B.obj x)⟩),
      let Z (x : InducedCategory _ (map z).obj) :
        LabelledTotal (restrictMarkedMapCoherentAction A n P hP).action :=
        ⟨op (L.obj (op (B.obj x))), m x⟩
      ∃ (c : ∀ {x y}, (x ⟶ y) → (Z x ⟶ Z y))
        (i : ∀ x, FX.obj x ≅ (⟨B.obj (K.obj x), m (K.obj x)⟩ : P.fullsubcategory.CoGrothendieck)),
        (∀ {x y} (g : x ⟶ y), B.map g ≫ v y ≫ π = v x ≫ π) ∧
        (∀ x, (v (K.obj x)).left = χ.hom.app (K.obj x) ≫ u x) ∧
        (∀ x, c (𝟙 x) = 𝟙 _) ∧
        (∀ {x y w} (g : x ⟶ y) (k : y ⟶ w), c (g ≫ k) = c g ≫ c k) ∧
        (∀ {x y} (f : x ⟶ y), ∃ g : B.obj x ⟶ (T1).X,
          g • v x = B.map f ≫ v y ∧
          (c f).base.unop = ⟨(B.map f).op, (show B.obj x ⟶ (T1).X from g⁻¹)⟩) ∧
        (∀ x, (i x).hom.base.left ≫ χ.hom.app (K.obj x) =
          (sliceExtensionTotalComparisonProjection P.fullsubcategory).hom.app ((map p).obj x)) ∧
        (∀ {x y} (g : x ⟶ y),
          markedMapTotalCurveMap P ((i x).inv ≫ FX.map g ≫ (i y).hom) =
            markedLabelCurve T1 W.over A n P hP (c (K.map g))) ∧
        VerticalCurveModel (J ⋙ map H) (B := fun x => (B.obj x).left)
          (fun x => (m x).obj.of.obj.curve)
          (fun g => markedLabelCurve T1 W.over A n P hP (c g)) χ.hom.app

attribute [local irreducible] sliceExtension sliceExtensionTotalComparison
/-- From the model on the quotient, obtain the section test on the good pair. -/
theorem verticalSectionPoint (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP

    let J := inducedFunctor (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    let Q := quotientSlice (T1).X (Over.mk (𝟙 S))
    let E := torsorTotalSpace T1 ⋙ Mod.forget (D := Over S) (T1).X
    let Y := stackActionQuotientSlicePresentation T1 X act
    ∀ (a : (stackActionQuotient T1 X act).X.toSchPseudofunctor ⟶ markedCurveStack n),
      VerticalLabelledCurves W n b hP hX a →
    ∀ p₀ : M ⟶ (stackActionQuotient T1 X act).X.toSchPseudofunctor,
    let H := p₀ ≫ a
    let V := map p₀ ⋙ sliceExtensionTotalComparison Y.1 ⋙ Y.2.val.functor
    let R := V ⋙ forget _
    let χ := Functor.isoWhiskerLeft (J ⋙ map p₀) (actionQuotientUnderlyingTestMarking T1 X act).val
    ∀ (t : Q.CoGrothendieck) (r : R ⟶ (Functor.const _).obj t)
      (sec : (map z ⋙ R) ⋙ forget Q ⟶ (map z ⋙ R) ⋙ E)
      (_hs : sec ≫ Functor.whiskerLeft (map z ⋙ R) (torsorTotalProjection T1) = 𝟙 _)
      (u : ∀ x : C.CoGrothendieck, x.base ⟶ ((torsorTotalSpace T1).obj t).X.left)
      (_hu : ∀ x, (sec.app x ≫ E.map (r.app ((map z).obj x))).left = χ.hom.app (K.obj x) ≫ u x),
    let π := t.fiber.π
    pointedEvaluationDiagramTest T1 X act (map z ⋙ V) sec (Functor.isoWhiskerLeft K χ) (VerticalSectionWitness W n b π z u H) := by
  intro P A hP hX X act J K Q E Y a model p₀ H V R χ t r sec hs u hu
  refine verticalSectionData W n b z H hP hX V t r sec hs χ u hu ?_
  intro m Z arrows hδ
  exact verticalCurveModel_comp J p₀ a (fun x => (m x).obj.of.obj.curve)
    (fun g => markedLabelCurve T1 W.over A n P hP (arrows g)) χ.hom.app
    (model (J ⋙ map p₀) (fun x => sec.app x) (fun x => NatTrans.congr_app hs x) m arrows hδ)

/-- From the model on the quotient, obtain the section test on the good pair. -/
theorem verticalSectionTest (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP
    letI := a₀.pair.action
    letI := a₀.pair.torsorObject.act
    let π := a₀.pair.torsorObject.π
    let q := stackActionQuotientForget T1 X act
    let M := (a₀.mixed q).X.toSchPseudofunctor
    let z := (a₀.principalProjection q).left
    let u := fun x : (a₀.principalCover q).X.toSchPseudofunctor.CoGrothendieck => x.fiber.snd.down.as
    ∀ a : (stackActionQuotient T1 X act).X.toSchPseudofunctor ⟶ markedCurveStack n,
      VerticalLabelledCurves W n b hP hX a →
    let H : M ⟶ markedCurveStack n := (a₀.toQuotient q).left ≫ a
    goodPairSectionTest a₀ X act (VerticalSectionWitness W n b π z u H) := by
  intro P A hP hX X act π q M z u a model H
  unfold goodPairSectionTest
  intro q' Y Q c z' V R t E χ r sec _hs hs hu
  exact verticalSectionPoint W n b z hP hX a model (a₀.toQuotient q).left t r sec hs u hu

end HodgeAtoms
