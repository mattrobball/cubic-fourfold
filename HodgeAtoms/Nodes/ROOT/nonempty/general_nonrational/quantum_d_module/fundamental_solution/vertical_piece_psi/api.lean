module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.curve_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.curve_model
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation

/-- The evaluation test is monotone in its conclusion. -/
theorem pointedEvaluationDiagramTest_mono
    (G : Grp (Over S)) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : SchPseudofunctor.{0}} (W : C.CoGrothendieck ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (s : B ⟶ E) (χ : B ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget C)
      {R R' : (C ⟶ sliceExtension X.val) → Prop},
      pointedEvaluationDiagramTest G X A W s χ R →
        (∀ p, R p → R' p) → pointedEvaluationDiagramTest G X A W s χ R' := by
  intro H V B E s χ R R' h step
  unfold pointedEvaluationDiagramTest at *
  intro ev unit mark p i hi
  exact step p (h p i hi)

/-- A consequence of a property holding on every pointed section diagram
also holds on every such diagram. -/
theorem goodPairSectionTest_mono {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val)
    {R R' : ((a.principalCover (stackActionQuotientForget GTor(r) X A)).X.toSchPseudofunctor ⟶
      sliceExtension X.val) → Prop}
    (h : goodPairSectionTest a X A R) (step : ∀ p, R p → R' p) :
    goodPairSectionTest a X A R' := by
  unfold goodPairSectionTest at *
  intro q P H c z W V t E χ ρs sec hρ hs hu
  exact pointedEvaluationDiagramTest_mono _ _ _ _ _ _ (h ρs sec hρ hs hu) step

/-- Total spaces and their markings determine the presentation. -/
theorem VerticalCurveModel_iff {D : Type*} [Category* D] {n : ℕ}
    (A : D ⥤ (markedCurveStack.{0} n).CoGrothendieck)
    {B : D → Scheme.{0}} (C : ∀ x, PointedPrestableFamily (B x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (b : ∀ x, B x ⟶ (A.obj x).base) :
    VerticalCurveModel A C u b ↔
  let M (x : D) := MarkedCurveSections.familyOf (T := (A.obj x).base) (A.obj x).fiber
  ∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
    (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map ((C x).toBase ≫ b x)) ∧
    (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom =
      yoneda.map (b x) ≫ ((M x).marking i).hom) ∧
    ∀ {x y} (f : x ⟶ y), yoneda.map (u f) ≫ (e y).hom =
      (e x).hom ≫ Stack.markedCurveTotalMap (A.map f) := Iff.rfl

/-- Change the chosen presentation of the marked scheme families. -/
theorem verticalCurveModel_transport {D : Type*} [Category* D] {n : ℕ}
    (A : D ⥤ (markedCurveStack.{0} n).CoGrothendieck)
    {B B' : D → Scheme.{0}}
    (C : ∀ x, PointedPrestableFamily (B x) n) (C' : ∀ x, PointedPrestableFamily (B' x) n)
    (u : ∀ {x y : D}, (x ⟶ y) → ((C x).total ⟶ (C y).total))
    (u' : ∀ {x y : D}, (x ⟶ y) → ((C' x).total ⟶ (C' y).total))
    (b : ∀ x, B x ⟶ (A.obj x).base) (b' : ∀ x, B' x ⟶ (A.obj x).base)
    (d : ∀ x, B' x ⟶ B x) (e : ∀ x, (C' x).total ≅ (C x).total)
    (hd : ∀ x, d x ≫ b x = b' x)
    (hp : ∀ x, (e x).hom ≫ (C x).toBase = (C' x).toBase ≫ d x)
    (hm : ∀ x i, (C' x).marking i ≫ (e x).hom = d x ≫ (C x).marking i)
    (hn : ∀ {x y} (g : x ⟶ y), u' g ≫ (e y).hom = (e x).hom ≫ u g)
    (ha : VerticalCurveModel A C u b) : VerticalCurveModel A C' u' b' := by
  obtain ⟨t, ht, ht', ht''⟩ := ha
  refine ⟨fun x => yoneda.mapIso (e x) ≪≫ t x, ?_, ?_, ?_⟩
  · intro x
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ht]
    rw [← yoneda.map_comp, ← Category.assoc, hp, Category.assoc, hd]
  · intro x i
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← yoneda.map_comp, hm, yoneda.map_comp, Category.assoc, ht',
      ← Category.assoc, ← yoneda.map_comp, hd]
  · intro x y g
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← yoneda.map_comp, hn, yoneda.map_comp, Category.assoc, ht'',
      Category.assoc]

end HodgeAtoms
