module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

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

/-- A labelled family on the full image, including the chart marking, gives an
associated diagram presenting the same classifier by postcomposition. -/
theorem verticalAssociatedDiagram (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    {U N : Over S} [ModObj (T1).X U] (π : U ⟶ N)
    (Yb : Over N.left) (cover : U ⊗ W.over ⟶ (Over.map N.hom).obj Yb)
    (ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := (T1).X) (X := U))
      (ModObj.smul (M := (T1).X) (X := W.over)) π Yb cover)
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left) (H : M ⟶ markedCurveStack n)
    (p : C ⟶ sliceExtension (degreeStableMapProperty W n b).fullsubcategory) :
    let R := stableMapSlicePseudofunctor Yb.hom n
    let J := inducedFunctor (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    (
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
          (fun g => markedLabelCurve T1 W.over A n P hP (c g)) χ.hom.app) →
        ∃ (D : InducedCategory _ (map z).obj ⥤ R.CoGrothendieck)
          (baseIso : D ⋙ totalProj R ≅ J ⋙ forget M),
          (∀ x : C.CoGrothendieck,
            (D.obj (K.obj x)).base.hom =
              baseIso.hom.app (K.obj x) ≫ u x ≫ π.left) ∧
          VerticalCurveModel (J ⋙ map H)
            (B := fun x => (D.obj x).base.left) (fun x => (D.obj x).fiber.obj.of.obj.curve)
            (fun g => markedMapTotalCurveMap (stableMapObjectProperty Yb.hom n) (D.map g))
            baseIso.hom.app ∧
          ∀ (Ψ : M ⟶ sliceExtension R)
            (j : J ⋙ map Ψ ⋙ sliceExtensionTotalComparison R ≅ D),
            (∀ x, (j.hom.app x).base.left ≫ baseIso.hom.app x =
              (sliceExtensionTotalComparisonProjection R).hom.app ((map Ψ).obj (J.obj x))) →
            mixedSectionCurveComparison W n b N.hom U Yb cover
              z u p Ψ := by
  intro R J K data
  obtain ⟨hP, B, χ, v, m, c, i, hb, hv, hi, hc, hl, hi', hn, hmodel⟩ := data
  let P := degreeStableMapProperty W n b
  obtain ⟨D, hd, e, hdmap, hen, he⟩ := labelledAssociatedBundleDiagram T1 W.over n P hP
    ha B v hb m (fun x => degreeStableMapProperty_stable (m x).property) c hi hc hl
  obtain ⟨biso, hbi⟩ := mixedChartBaseMark R D (B ⋙ Over.forget S) _ χ
    (fun x => (v x).left ≫ π.left) hd hdmap
  refine ⟨D, biso, ?_, ?_, ?_⟩
  · intro x
    rw [hbi, Category.assoc, ← Category.assoc (χ.hom.app _), ← hv]
    exact (Over.w (eqToHom (hd (K.obj x)))).symm
  · exact verticalCurveModel_transport _ _ _ _ _ _ _ (fun x => (eqToHom (hd x)).left)
      e (fun x => (hbi x).symm) (fun x => (he x).1) (fun x => (he x).2.1) hen hmodel
  · intro Ψ j hj
    let j' : map (z ≫ Ψ) ⋙ sliceExtensionTotalComparison R ≅ K ⋙ D :=
      Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso z Ψ) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft K j
    refine mixedChartCurveComparison W n b N.hom U Yb cover z u p Ψ (K ⋙ D)
      (fun x => ⟨B.obj (K.obj x), m (K.obj x)⟩) j' i (fun x => χ.app (K.obj x))
      (fun x => (eqToHom (hd (K.obj x))).left) (fun x => (v (K.obj x)).left)
      (fun x => e (K.obj x)) hi' ?_ hv ?_ (fun x => he (K.obj x))
    · intro x
      have hh := hj (K.obj x)
      rw [hbi] at hh
      have h : j'.hom.app x = j.hom.app (K.obj x) := by
        simp [j', Pseudofunctor.CoGrothendieck.mapCompIso]
      rw [h]
      exact hh
    · intro x y g
      exact (hen (K.map g)).trans (congrArg ((e (K.obj x)).hom ≫ ·) (hn g).symm)

end HodgeAtoms
