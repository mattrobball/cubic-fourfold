module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.over
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.diagram
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking

/-- A diagram of stable maps with compatible chart identifications extends
to a family over the mixed base with the same comparison. -/
theorem mixedFamilyOfChartDiagram
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {N : Over S} (U : Over S) (π : U ⟶ N) (Y : Over N.left)
    (cover : U ⊗ X.over ⟶ (Over.map N.hom).obj Y)
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left)
    (L : (M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)) → Prop)
    {D : Type*} [Category* D] (K : C.CoGrothendieck ⥤ D) :
    letI := degreeStableMapProperty_isClosed X n β
    let P := degreeStableMapProperty X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let Q := stableMapObjectProperty Y.hom n
    ∀ (B : D ⥤ Over S) (v : ∀ x, B.obj x ⟶ U)
      (χ : ∀ x, (B.obj (K.obj x)).left ≅ x.base)
      (p : C ⟶ sliceExtension P.fullsubcategory),
      let F := map p ⋙ sliceExtensionTotalComparison P.fullsubcategory
      ∀ (d : ∀ x, (F.obj x).base ⟶ B.obj (K.obj x)),
        (∀ x, (d x).left ≫ (χ x).hom =
          (sliceExtensionTotalComparisonProjection P.fullsubcategory).hom.app ((map p).obj x)) →
        (∀ x, (v (K.obj x)).left = (χ x).hom ≫ u x) →
        (∀ (W : D ⥤ Q.fullsubcategory.CoGrothendieck)
          (b : ∀ x, (W.obj x).base = Over.mk ((v x).left ≫ π.left)),
          (∀ {x y} (f : x ⟶ y), (W.map f).base.left ≫ (eqToHom (b y)).left =
            (eqToHom (b x)).left ≫ (B.map f).left) →
          ∃ Φ, L Φ ∧
            ∃ j : map (z ≫ Φ) ⋙ sliceExtensionTotalComparison Q.fullsubcategory ≅ K ⋙ W,
              ∀ x, (j.hom.app x).base.left ≫ (eqToHom (b (K.obj x))).left ≫ (χ x).hom =
                (sliceExtensionTotalComparisonProjection Q.fullsubcategory).hom.app ((map (z ≫ Φ)).obj x)) →
    (
    ∃ (m : ∀ x, P.fullsubcategory.obj ⟨op (B.obj x)⟩)
      (W' : D ⥤ Q.fullsubcategory.CoGrothendieck)
      (b : ∀ x, (W'.obj x).base = Over.mk ((v x).left ≫ π.left))
      (e : ∀ x, (W'.obj x).fiber.obj.of.obj.curve.total ≅ (m x).obj.of.obj.curve.total)
      (i : ∀ x, F.obj x ≅ (⟨B.obj (K.obj x), m (K.obj x)⟩ : P.fullsubcategory.CoGrothendieck)),
      (∀ x, (i x).hom.base = d x) ∧
      (∀ {x y} (f : x ⟶ y), (W'.map f).base.left ≫ (eqToHom (b y)).left =
        (eqToHom (b x)).left ≫ (B.map f).left) ∧
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (W'.map (K.map f)) ≫ (e (K.obj y)).hom =
        (e (K.obj x)).hom ≫ markedMapTotalCurveMap P ((i x).inv ≫ F.map f ≫ (i y).hom)) ∧
      ∀ x, (e x).hom ≫ (m x).obj.of.obj.curve.toBase =
          (W'.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (b x)).left ∧
        (∀ i, (W'.obj x).fiber.obj.of.obj.curve.marking i ≫ (e x).hom =
          (eqToHom (b x)).left ≫ (m x).obj.of.obj.curve.marking i) ∧
        ∃ j : (m x).obj.of.obj.curve.total ⟶ (U ⊗ X.over).left,
          j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left = (m x).obj.of.obj.curve.toBase ≫ (v x).left ∧
          j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left = (m x).obj.of.obj.map ≫ pullback.fst X.structureMap (B.obj x).hom ∧
          (W'.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (W'.obj x).base.hom =
            (e x).hom ≫ j ≫ cover.left) →
      ∃ Φ, L Φ ∧ mixedSectionCurveComparison X n β N.hom U Y cover z u p Φ := by
  intro P Q B v χ p F d hj hu extend data
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed X n β
  let : Q.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.hom n
  refine data.elim fun m data => data.elim fun D data => data.elim fun b data =>
    data.elim fun e data => data.elim fun i hi => ?_
  have fam := extend D b hi.2.1
  refine fam.elim fun Φ h => h.2.elim fun j' hj' => ⟨Φ, h.1, ?_⟩
  refine mixedChartCurveComparison X n β N.hom U Y cover z u p Φ (K ⋙ D)
    (fun x => ⟨B.obj (K.obj x), m (K.obj x)⟩) j' i χ
    (fun x => (eqToHom (b (K.obj x))).left) (fun x => (v (K.obj x)).left)
    (fun x => e (K.obj x)) ?_ hj' hu hi.2.2.1 (fun x => hi.2.2.2 (K.obj x))
  intro x
  rw [hi.1]
  exact hj x

/-- For the action induced by postcomposition, the principal section
test admits a family over the mixed base with the prescribed comparison. -/
theorem mixedFamilyOfBundleComparison
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {r : ℕ} [ModObj (GTor(r)).X X.over]
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    {Q : StackOver S}
    (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    letI := degreeStableMapProperty_isClosed X n β
    let P := degreeStableMapProperty X n β
    let A₀ := TargetPresheafAction.ofModObj GTor(r) X.over
    letI := a.pair.action
    let U := a.pair.torsorObject.E
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj GTor(r)).obj (op V))
      (m : MarkedMapObject X.structureMap V.hom n),
      P.prop ⟨op V⟩ m → P.prop ⟨op V⟩ ((markedMapPostcompAct A₀ n V g).obj m))
      (_hY : ∀ V, IsGroupoid ((stableMapSlicePseudofunctor Y.hom n).obj ⟨V⟩))
      (_ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
        (ModObj.smul (M := (GTor(r)).X) (X := X.over)) a.pair.torsorObject.π Y cover),
    let A := restrictMarkedMapCoherentAction A₀ n P hP
    let z := map (a.principalProjection q).left
    let D := InducedCategory _ z.obj
    let J := inducedFunctor z.obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory z
    ∀ (B : D ⥤ Over S) (v : ∀ x, B.obj x ⟶ a.pair.torsorObject.E)
      (χ : B ⋙ Over.forget S ≅ J ⋙ Pseudofunctor.CoGrothendieck.forget _)
      (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory),
      let F := map p ⋙ sliceExtensionTotalComparison P.fullsubcategory
      ∀ (d : ∀ x, (F.obj x).base ⟶ B.obj (K.obj x)),
        pointedBundleComparison GTor(r) A K B a.pair.torsorObject.π v F d →
        (∀ x, (d x).left ≫ χ.hom.app (K.obj x) =
          (sliceExtensionTotalComparisonProjection P.fullsubcategory).hom.app ((map p).obj x)) →
        (∀ x, (v (K.obj x)).left = χ.hom.app (K.obj x) ≫ x.fiber.snd.down.as) →
      ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n), Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) ∧
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ := by
  refine fun hP hY ha B v χ p d hcomp hj hu => ?_
  let P := degreeStableMapProperty X n β
  let U := a.pair.torsorObject.E
  let K := Stacks.CategoryTheory.Functor.toInducedCategory (map (a.principalProjection q).left)
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed X n β
  let := stableMapObjectProperty_isClosed Y.hom n
  have data := labelledPointedBundleDiagram GTor(r) X.over n P hP
    (fun m => degreeStableMapProperty_stable m.property) K B a.pair.torsorObject.π v _ d hcomp Y cover ha
  refine mixedFamilyOfChartDiagram X n β U a.pair.torsorObject.π Y cover
    (a.principalProjection q).left (fun x => x.fiber.snd.down.as)
    (fun Φ => Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
      (StackOver.twoFibreProductSnd q a.classifying).left))
    K B v (fun x => χ.app (K.obj x)) p d hj hu ?_ data
  exact fun D b hd => mixedChartOverBase a q Y.hom n hY D (B ⋙ Over.forget S) χ
    (fun x => (v x).left ≫ a.pair.torsorObject.π.left) b hd
    (fun x => (congrArg (· ≫ a.pair.torsorObject.π.left) (hu x)).trans (Category.assoc _ _ _))

/-- For the action induced by postcomposition, the principal section
test admits a family over the mixed base with the prescribed comparison. -/
theorem mixedSectionFamilyExists
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {r : ℕ} [ModObj (GTor(r)).X X.over]
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y) :
    letI := degreeStableMapProperty_isClosed X n β
    let P := degreeStableMapProperty X n β
    let A₀ := TargetPresheafAction.ofModObj GTor(r) X.over
    letI := a.pair.action
    let U := a.pair.torsorObject.E
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj GTor(r)).obj (op V))
      (m : MarkedMapObject X.structureMap V.hom n),
      P.prop ⟨op V⟩ m → P.prop ⟨op V⟩ ((markedMapPostcompAct A₀ n V g).obj m))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
      (_hY : ∀ V, IsGroupoid ((stableMapSlicePseudofunctor Y.hom n).obj ⟨V⟩))
      (_ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := U))
        (ModObj.smul (M := (GTor(r)).X) (X := X.over)) a.pair.torsorObject.π Y cover),
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hX⟩
    let A := restrictMarkedMapCoherentAction A₀ n P hP
    let q := stackActionQuotientForget GTor(r) M A
    goodPairSectionTest a M A (fun p =>
      ∃ Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n), Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd q a.classifying).left) ∧
      mixedSectionCurveComparison X n β a.pair.quotient.hom U Y cover
        (a.principalProjection q).left (fun x => x.fiber.snd.down.as) p Φ) := by
  intro P A₀ U hP hX hY ha M A q
  let : P.IsClosedUnderMapObj := degreeStableMapProperty_isClosed X n β
  let := stableMapObjectProperty_isClosed Y.hom n
  refine goodPairSectionTest_of_pointedBundleComparison a M A _ ?_
  exact mixedFamilyOfBundleComparison X n β a q Y cover hP hY ha

end HodgeAtoms
