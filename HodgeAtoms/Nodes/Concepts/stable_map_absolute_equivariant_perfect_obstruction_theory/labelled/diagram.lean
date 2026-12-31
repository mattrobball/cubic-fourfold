module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.api
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle


public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target.diagram
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.orbit

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj
namespace HodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S) [ModObj T.X Y]
    (n : ℕ) (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
local notation "A₀" => TargetPresheafAction.ofModObj T Y

/-- A labelled diagram of stable maps and compatible lifts to a torsor
give a diagram of stable maps to the associated bundle. The curve isomorphisms
preserve the markings and identify both coordinates of each evaluation. -/
theorem labelledAssociatedBundleDiagram
    (h : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A₀ n U g).obj X))
    {U B : Over S} [ModObj T.X U] {π : U ⟶ B} {Z : Over B.left}
    {cover : U ⊗ Y ⟶ (Over.map B.hom).obj Z}
    (ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := T.X) (X := U))
      (ModObj.smul (M := T.X) (X := Y)) π Z cover)
    {D : Type*} [Category* D] (R : D ⥤ Over S)
    (p : ∀ x, R.obj x ⟶ U)
    (hb : ∀ {x y} (f : x ⟶ y), R.map f ≫ p y ≫ π = p x ≫ π) :
    let A := (restrictMarkedMapCoherentAction A₀ n P h).action
    let L := (yonedaGrp.obj T).singleObjSection.toFunctor
    ∀ (m : ∀ x, A.obj ⟨L.obj (op (R.obj x))⟩)
      (_hs : ∀ x, (m x).obj.of.obj.IsStableMap),
      let X (x : D) : LabelledTotal A := ⟨op (L.obj (op (R.obj x))), m x⟩
      ∀ (c : ∀ {x y : D}, (x ⟶ y) → (X x ⟶ X y))
        (_hi : ∀ x, c (𝟙 x) = 𝟙 _)
        (_hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), c (f ≫ g) = c f ≫ c g)
        (_hl : ∀ {x y} (f : x ⟶ y), ∃ g : R.obj x ⟶ T.X,
          g • p x = R.map f ≫ p y ∧
          (c f).base.unop = ⟨(R.map f).op, (show R.obj x ⟶ T.X from g⁻¹)⟩),
    let ξ (x : D) := (m x).obj
    let V := R ⋙ Over.forget S
    let v (x : D) := (R.obj x).hom
    let u (x : D) := (p x).left
    let Q := stableMapObjectProperty Z.hom n
    ∃ (W : D ⥤ Q.fullsubcategory.CoGrothendieck)
      (b : ∀ x, (W.obj x).base = Over.mk (u x ≫ π.left))
      (e : ∀ x, (W.obj x).fiber.obj.of.obj.curve.total ≅ (ξ x).of.obj.curve.total),
      (∀ {x y} (f : x ⟶ y), (W.map f).base.left ≫ (eqToHom (b y)).left =
        (eqToHom (b x)).left ≫ V.map f) ∧
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (W.map f) ≫ (e y).hom =
        (e x).hom ≫ markedLabelCurve T Y A₀ n P h (c f)) ∧
      ∀ x, (e x).hom ≫ (ξ x).of.obj.curve.toBase =
          (W.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (b x)).left ∧
        (∀ i, (W.obj x).fiber.obj.of.obj.curve.marking i ≫ (e x).hom =
          (eqToHom (b x)).left ≫ (ξ x).of.obj.curve.marking i) ∧
        ∃ j : (ξ x).of.obj.curve.total ⟶ (U ⊗ Y).left,
          j ≫ (fst U Y).left = (ξ x).of.obj.curve.toBase ≫ u x ∧
          j ≫ (snd U Y).left = (ξ x).of.obj.map ≫ pullback.fst Y.hom (v x) ∧
          (W.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (W.obj x).base.hom =
            (e x).hom ≫ j ≫ cover.left := by
  intro A L m hs X c hi hc hl ξ V v u
  have base {x y : D} (f : x ⟶ y) : (c f).base.unop.base.unop = R.map f := by
    obtain ⟨g, _, hg⟩ := hl f
    rw [hg]
    rfl
  refine associatedBundleStableDiagram ha V v u (fun x => Over.w (p x))
    (fun f => congrArg Over.Hom.left (hb f)) ξ hs
    (fun f => markedLabelCurve T Y A₀ n P h (c f)) ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [hi, markedLabelCurve_id]
  · intro x y z f g
    rw [hc, markedLabelCurve_comp]
  · intro x y f
    have w := (markedLabelCurve_cartesian T Y A₀ n P h (c f)).1
    rw [base] at w
    exact w
  · intro x y f i
    have w := (markedLabelCurve_cartesian T Y A₀ n P h (c f)).2 i
    rw [base] at w
    exact w
  · intro x y f j k hj hx hk hy
    obtain ⟨g, hp, hg⟩ := hl f
    refine markedLabelCurve_orbit T Y n P h ha (c f) (p x) (p y) g ?_ ?_ j k hj hx hk hy
    · rw [hg]
      exact (yonedaGrp.obj T).singleObjFiber_def _
    · rw [base]
      exact hp

end HodgeAtoms
