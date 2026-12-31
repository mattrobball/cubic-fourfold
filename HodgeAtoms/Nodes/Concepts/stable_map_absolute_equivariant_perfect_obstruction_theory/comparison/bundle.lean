module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.pointed.api
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.classified
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.diagram
public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj
namespace HodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

/-- Labelled descent data with a specified ordinary diagram and base
arrows for its comparison along the chart. -/
def pointedBundleComparison {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {C D : Type*} [Category* C] [Category* D] (K : C ⥤ D) (B : D ⥤ Over S)
    {U N : Over S} [ModObj G.X U] (π : U ⟶ N) (p : ∀ x, B.obj x ⟶ U)
    (T : C ⥤ F.CoGrothendieck) (d : ∀ x, (T.obj x).base ⟶ B.obj (K.obj x)) : Prop :=
    let L := (yonedaGrp.obj G).singleObjSection.toFunctor
    (∀ {x y} (f : x ⟶ y), B.map f ≫ p y ≫ π = p x ≫ π) ∧
    ∃ m' : ∀ x, A.action.obj ⟨L.obj (op (B.obj x))⟩,
      let Z (x : D) : LabelledTotal A.action := ⟨op (L.obj (op (B.obj x))), m' x⟩
      ∃ c : ∀ {x y : D}, (x ⟶ y) → (Z x ⟶ Z y),
      (∀ x, c (𝟙 x) = 𝟙 _) ∧
      (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g) ∧
      (∀ {x y} (f : x ⟶ y), ∃ g : B.obj x ⟶ G.X,
        g • p x = B.map f ≫ p y ∧
        (c f).base.unop = ⟨(B.map f).op, (show B.obj x ⟶ G.X from g⁻¹)⟩) ∧
      ∀ m : ∀ x, F.obj ⟨op (B.obj (K.obj x))⟩,
      let X (x : C) : F.CoGrothendieck := ⟨B.obj (K.obj x), m x⟩
      ∀ (Q : ∀ x y, (X x ⟶ X y) → (Z (K.obj x) ⟶ Z (K.obj y)) → Prop)
        (_q : unitLabelledPointRecovery (yonedaGrp.obj G) A (K ⋙ B) m (fun x => m' (K.obj x)) Q),
      ∃ i : ∀ x, T.obj x ≅ X x,
        (∀ x, (i x).hom.base = d x) ∧
        ∀ {x y} (f : x ⟶ y), Q x y ((i x).inv ≫ T.map f ≫ (i y).hom) (c (K.map f))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
open Pseudofunctor.CoGrothendieck (forget)

/-- The base arrows of the pointed diagram comparison are the chart
marking followed by the canonical unit identification. -/
theorem classifiedPointedComparison {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    {C M : Type*} [Category* C] [Category* M] (z : C ⥤ M)
    (W : M ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let D := InducedCategory M z.obj
    let J := inducedFunctor z.obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory z
    let R := W ⋙ forget _
    let B := (J ⋙ R) ⋙ forget H
    let U := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (t : H.CoGrothendieck) (r : R ⟶ (Functor.const _).obj t)
      (s : (z ⋙ R) ⋙ forget H ⟶ (z ⋙ R) ⋙ U)
      (_hs : s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _),
    let p (x : D) : B.obj x ⟶ ((torsorTotalSpace G).obj t).X := s.app x ≫ U.map (r.app (J.obj x))
    let E := pointedQuotientEvaluationFunctor G A hF (z ⋙ W) s
    let V := coherentActionUnitLabelledDiagram A hF (K ⋙ B) E.val E.property.1
    ∀ (T : C ⥤ F.CoGrothendieck) (j : T ≅ V.val),
      pointedBundleComparison G A K B t.fiber.π p T
        (fun x => (j.hom.app x).base ≫ eqToHom (Functor.congr_obj V.property x)) := by
  intro H D J K R B U t r s hs p E V T j
  obtain ⟨hb, m, l, hi, hc, hl, hp⟩ := classifiedPointedDiagram G A hF z W t r s hs
  exact ⟨hb, m, l, hi, hc, hl, fun m' Q h => hp m' Q h T j⟩

variable {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (n : ℕ) (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
local notation "A₀" => TargetPresheafAction.ofModObj T Y

/-- A classified quotient diagram of stable maps gives an associated
bundle diagram, agreeing with pointed evaluation on the chart. -/
theorem labelledPointedBundleDiagram
    (h : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A₀ n U g).obj X))
    (stable : ∀ {U} (m : P.fullsubcategory.obj ⟨op U⟩), m.obj.of.obj.IsStableMap)
    {C D : Type*} [Category* C] [Category* D] (K : C ⥤ D) (B : D ⥤ Over S)
    {L N : Over S} [ModObj T.X L] (π : L ⟶ N) (p : ∀ x, B.obj x ⟶ L)
    (F : C ⥤ P.fullsubcategory.CoGrothendieck) (d : ∀ x, (F.obj x).base ⟶ B.obj (K.obj x))
    (hcomp : pointedBundleComparison T (restrictMarkedMapCoherentAction A₀ n P h) K B π p F d) :
    ∀ (Z : Over N.left) (cover : L ⊗ Y ⟶ (Over.map N.hom).obj Z)
      (_ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := T.X) (X := L))
        (ModObj.smul (M := T.X) (X := Y)) π Z cover),
    let Q := stableMapObjectProperty Z.hom n
    ∃ (m : ∀ x, P.fullsubcategory.obj ⟨op (B.obj x)⟩)
      (W' : D ⥤ Q.fullsubcategory.CoGrothendieck)
      (b : ∀ x, (W'.obj x).base = Over.mk ((p x).left ≫ π.left))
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
        ∃ j : (m x).obj.of.obj.curve.total ⟶ (L ⊗ Y).left,
          j ≫ (fst L Y).left = (m x).obj.of.obj.curve.toBase ≫ (p x).left ∧
          j ≫ (snd L Y).left = (m x).obj.of.obj.map ≫ pullback.fst Y.hom (B.obj x).hom ∧
          (W'.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (W'.obj x).base.hom =
            (e x).hom ≫ j ≫ cover.left := by
  intro Z cover ha Q
  unfold pointedBundleComparison at hcomp
  obtain ⟨hb, m, l, hi, hc, hl, hpoint⟩ := hcomp
  obtain ⟨i, bi, ni⟩ := hpoint (fun x => m (K.obj x)) _
    (markedLabelledPointComparison T Y A₀ n P h (K ⋙ B) (fun x => m (K.obj x)))
  obtain ⟨W', b, e, hd, hn, hk⟩ := labelledAssociatedBundleDiagram T Y n P h
    ha B p hb m (fun x => stable (m x)) l hi hc hl
  refine ⟨m, W', b, e, i, bi, hd, ?_, hk⟩
  intro x y f
  exact (hn (K.map f)).trans (congrArg ((e (K.obj x)).hom ≫ ·) (ni f).symm)

end HodgeAtoms
