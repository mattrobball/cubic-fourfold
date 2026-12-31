module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_curves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_precompose
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom.api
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


/-- Compare the bare central family with a specified component map over
any test stack, with the exact label function on the ordered chart. -/
theorem bigJFixed_nocut_test {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
  [AlgebraicGeometry.IsClosedImmersion f.left] {m h₀ : ℕ} (u : Fin 0 ↪ Fin m) (σ : Fin h₀ → Fin m)
  (d : IntegralSingularHomology 2 (ComplexPoint F.over))
  (β : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
  (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
  (X : FppfSliceStack S)
  (p : X.val ⟶ Degree(F, m+1, d))
  (q : ∀ j, X.val ⟶ Degree(Y, (Finset.univ.filter fun a => σ a = u j).card + 1, β j))
  (α : X.val ⟶ Degree(Y, h₀+1, total))
  (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom ((Finset.univ.filter fun a => σ a = u j).card + 1) → Prop)
  (glued : bigJFixed_isOrderedGluing f u σ d β total X p q α tag lift)
  (eq : (show IntegralSingularHomology 2 (ComplexPoint Y.over) from
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) d) + ∑ j, β j = total)
  (free : ∀ i, (Finset.univ.filter fun a => σ a = i).card = 1)
  {Q : StackOver S} (j : StackOver.Hom Q (OnBase X))
  (x : StackOver.Hom Q (stableMapDMRealization Y (h₀+1) total))
  (c : Cell(Q.X,(stableMapDMRealization Y (h₀+1) total).X;
    x.left,(cmp j real(X,Y,h₀+1,total,α)).left)) :
    let y := cmp j real(X,F,m+1,d,p)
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
  intro y L R ρ
  obtain ⟨e,b,last,ordinary,hb,ht,hm,hn⟩ :=
    bigJFixed_nocut_curves f u σ d β total X p q α tag lift glued eq free
  have h := bigJFixed_family_test f X α p e b hn hb ht
    (fun x j => (Iso.comp_inv_eq (b x)).mpr (hm x j).symm) j
  have he : (e : Fin (h₀+1) → Fin (m+1)) = ρ := by
    funext t
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simpa only [ρ, Fin.snoc_last] using last
    · simpa only [ρ, Fin.snoc_castSucc] using ordinary i
  rw [← he]
  exact bigJFixed_family_precompose f e (cmp j real(X,Y,h₀+1,total,α)).left x.left y.left c h

end HodgeAtoms.Stack
