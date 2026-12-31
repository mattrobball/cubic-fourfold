module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_assemble
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
open Stack AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
set_option cleanup.letToHave false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "Degree(" Y "," h "," d ")" =>
  (degreeStableMapProperty Y h d).fullsubcategory

local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p


open Pseudofunctor (CoGrothendieck)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
theorem bigJFixed_family_iso {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {k m : ℕ} {δ : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (X : FppfSliceStack S) (α : X.val ⟶ Degree(Y,k,δ)) (p : X.val ⟶ Degree(F,m,β))
    (ρ : Fin k ≃ Fin m) :
    let A := CoGrothendieck.map α
    let B := CoGrothendieck.map p
    let g := fun x => (A.obj x).fiber.obj.of.obj
    let c := fun x => (B.obj x).fiber.obj.of.obj
    ∀ e : ∀ x, (c x).curve.total ≅ (g x).curve.total,
    (∀ {x y} (h : x ⟶ y), (e x).inv ≫ markedMapTotalCurveMap (degreeStableMapProperty F m β) (B.map h) =
      markedMapTotalCurveMap (degreeStableMapProperty Y k δ) (A.map h) ≫ (e y).inv) →
    (∀ x, (e x).hom ≫ (g x).curve.toBase = (c x).curve.toBase) →
    (∀ x, (e x).hom ≫ (g x).map ≫ pullback.fst _ _ = (c x).map ≫ pullback.fst _ _ ≫ i.left) →
    (∀ x l, (g x).curve.marking l ≫ (e x).inv = (c x).curve.marking (ρ l)) →
    ∀ {Q : StackOver S} (j : StackOver.Hom Q (OnBase X)),
    ∀ (x₁ : StackInGroupoids.Hom Q.X (stableMapDMRealization Y k δ).X)
      (x₂ : StackInGroupoids.Hom Q.X (stableMapDMRealization F m β).X),
    CoGrothendieck.map x₁ ⋙ sliceExtensionTotalComparison Degree(Y,k,δ) =
      (CoGrothendieck.map j.left ⋙ sliceExtensionTotalComparison X.val) ⋙ A →
    CoGrothendieck.map x₂ ⋙ sliceExtensionTotalComparison Degree(F,m,β) =
      (CoGrothendieck.map j.left ⋙ sliceExtensionTotalComparison X.val) ⋙ B →
    let L := CoGrothendieck.map x₁
    let R := CoGrothendieck.map x₂
    ∃ u : L ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1 := by
  intro A B g c e hn hb ht hm Q j x₁ x₂ h₁ h₂
  refine bigJFixed_family_assemble i (Q := Q) (δ := δ) (β := β) ρ x₁ x₂ ?_
  erw [h₁,h₂]
  let J := CoGrothendieck.map j.left ⋙ sliceExtensionTotalComparison X.val
  refine ⟨fun x => (e (J.obj x)).symm, fun h => (hn (J.map h)).symm, ?_, ?_, ?_⟩
  · intro x l r
    have h := congrArg ((e (J.obj x)).inv ≫ ·) (hb (J.obj x))
    rw [Iso.inv_hom_id_assoc] at h
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom r) h.symm)
  · intro x
    have h := congrArg ((e (J.obj x)).inv ≫ ·) (ht (J.obj x))
    rw [Iso.inv_hom_id_assoc] at h
    exact h.symm
  · intro x l r t
    exact (Category.assoc _ _ _).trans (congrArg (eqToHom l.symm ≫ ·) (hm (J.obj x) t))

end HodgeAtoms
