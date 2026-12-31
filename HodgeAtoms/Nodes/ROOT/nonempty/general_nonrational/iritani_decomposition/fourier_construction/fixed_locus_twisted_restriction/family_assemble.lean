module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_arrow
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
theorem bigJFixed_family_assemble {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {k m : ℕ} {δ : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β : IntegralSingularHomology 2 (ComplexPoint F.over)}
    (ρ : Fin k ≃ Fin m) {Q : StackOver S}
    (x₁ : StackInGroupoids.Hom Q.X (stableMapDMRealization Y k δ).X)
    (x₂ : StackInGroupoids.Hom Q.X (stableMapDMRealization F m β).X) :
    let L₀ := CoGrothendieck.map x₁
    let R₀ := CoGrothendieck.map x₂
    let L := L₀ ⋙ sliceExtensionTotalComparison Degree(Y,k,δ)
    let R := R₀ ⋙ sliceExtensionTotalComparison Degree(F,m,β)
    let G := fun x => (L.obj x).fiber.obj.of.obj
    let C := fun x => (R.obj x).fiber.obj.of.obj
    (∃ u : ∀ x, (G x).curve.total ≅ (C x).curve.total,
      (∀ {x y} (h : x ⟶ y), markedMapTotalCurveMap (degreeStableMapProperty Y k δ) (L.map h) ≫
        (u y).hom = (u x).hom ≫ markedMapTotalCurveMap (degreeStableMapProperty F m β) (R.map h)) ∧
      (∀ x (l : (L.obj x).base.left = x.base) (r : (R.obj x).base.left = x.base),
        (u x).hom ≫ (C x).curve.toBase ≫ eqToHom r = (G x).curve.toBase ≫ eqToHom l) ∧
      (∀ x, (u x).hom ≫ (C x).map ≫ pullback.fst _ _ ≫ i.left = (G x).map ≫ pullback.fst _ _) ∧
      ∀ x (l : (L.obj x).base.left = x.base) (r : (R.obj x).base.left = x.base) t,
        (eqToHom l.symm ≫ (G x).curve.marking t) ≫ (u x).hom =
          eqToHom r.symm ≫ (C x).curve.marking (ρ t)) →
    ∃ u : L₀ ⋙ stableMapCurve Y k δ ≅ R₀ ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R₀.obj z) = stableMapCurveBase (L₀.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R₀.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L₀.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L₀.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R₀.obj z)).1 := by
  intro L₀ R₀ L R G C h
  obtain ⟨u,hu,hb',ht',hm'⟩ := h
  let U : L₀ ⋙ stableMapCurve Y k δ ≅ R₀ ⋙ stableMapCurve F m β :=
    NatIso.ofComponents (fun z => u z) (by
      intro z w h
      change (stableMapCurve Y k δ).map (L₀.map h) ≫ (u w).hom =
        (u z).hom ≫ (stableMapCurve F m β).map (R₀.map h)
      erw [bigJFixed_family_arrow (Y := Y) (k := k) (δ := δ) (L₀.map h),
        bigJFixed_family_arrow (Y := F) (k := m) (δ := β) (R₀.map h)]
      exact hu h)
  exact ⟨U, fun z => hb' z (stableMapFamily_base (L₀.obj z)) (stableMapFamily_base (R₀.obj z)),
    ht', fun z => hm' z (stableMapFamily_base (L₀.obj z)) (stableMapFamily_base (R₀.obj z))⟩


end HodgeAtoms
