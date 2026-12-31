module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_inputs
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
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
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


open CategoryTheory.Functor

/-- On a split presentation through a connected component of the fixed stack, compare the ambient
component map with the pullback of the degree slice, for any arrow equal to the chosen one. -/
theorem bigJFixed_nocut_inputs_inclusion {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [AlgebraicGeometry.IsClosedImmersion f.left] {m h₀ : ℕ} (u : Fin 0 ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    ∀ (a : StackOver.Hom (OnBase X) (OnBase X)) (_ha : a = 𝟙 (OnBase X).toOver)
      (e : stableMapDMRealization F (m+1) d = OnBase X),
    let p := sliceMapOfStackOverHom (F := X) (H := X) a
    ∀
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (_glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (_eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
  (_free : ∀ i, (Finset.univ.filter fun a => σ a = i).card = 1)
  {Q : StackOver S} (j : StackOver.Hom Q (OnBase X))
  {U₀ : AffineEquivariantDMStack ℂ 1} {D : StackOver S} {ev : StackOver.Hom D U₀.toStackOver}
  {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U₀ ev c)
  (g : StackOver.Hom Q (OnBase I.stack))
  (ψ : StackOver.Hom (OnBase X) D)
  (v : StackOver.Hom D (stableMapDMRealization Y (h₀+1) total))
  (_sq : Cell(Q.X,D.X;g.left.vcomp I.component.left,j.left.vcomp ψ.left))
  (_gl : Cell((OnBase X).X,(stableMapDMRealization Y (h₀+1) total).X;
    ψ.left.vcomp v.left,real(X,Y,h₀+1,total,α).left))
  (y : StackOver.Hom Q (stableMapDMRealization F (m+1) d))
  (_hy : y = cmp j (eqToHom (congrArg StackOver.toOver e.symm))),
    let x := cmp g (cmp I.component v)
    let L := CoGrothendieck.map x.left
    let R := CoGrothendieck.map y.left
    let ρ : Fin (h₀+1) → Fin (m+1) :=
      Fin.snoc (α := fun _ => Fin (m+1)) (fun a => (σ a).castSucc) (Fin.last m)
    ∃ u : L ⋙ stableMapCurve Y (h₀+1) total ≅ R ⋙ stableMapCurve F (m+1) d,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F (m+1) d).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ f.left =
        ((stableMapFamily Y (h₀+1) total).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (ρ l) (R.obj z)).1 := by
  intro X a ha e p q α tag lift glued eq free Q j U₀ D ev c I g ψ v sq gl y hy
  subst hy
  exact bigJFixed_nocut_inputs f u σ d β total a ha e q α tag lift glued eq free j g I.component ψ v
    sq gl

end HodgeAtoms.Stack
