module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.family
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.StackificationModulesAnyUniverse

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- An identification of the chart base on objects, compatible with
base maps, yields the prescribed total projection marking. -/
theorem mixedChartBaseMark {B : Scheme.{0}}
    (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {D : Type*} [Category* D] (W : D ⥤ F.CoGrothendieck)
    (R L : D ⥤ Scheme.{0}) (χ : R ≅ L)
    (r : ∀ x, R.obj x ⟶ B)
    (b : ∀ x, (W.obj x).base = Over.mk (r x))
    (hb : ∀ {x y} (f : x ⟶ y), (W.map f).base.left ≫ (eqToHom (b y)).left =
      (eqToHom (b x)).left ≫ R.map f) :
    ∃ i : W ⋙ totalProj F ≅ L, ∀ x,
      i.hom.app x = (eqToHom (b x)).left ≫ χ.hom.app x := by
  let e : W ⋙ totalProj F ≅ R := NatIso.ofComponents
    (fun x => (Over.forget B).mapIso (eqToIso (b x))) (fun f => hb f)
  exact ⟨e ≪≫ χ, fun _ => rfl⟩

/-- Extend a relative stable family on all principal tests, keeping
the original identification of each test scheme in the resulting
comparison on the principal cover. -/
theorem relativeStableFamilyOfMarkedChart {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    {Y : Scheme.{0}} (sY : Y ⟶ a.pair.quotient.left) (n : ℕ) :
    let _C := (a.principalCover q).X.toSchPseudofunctor
    let G := (a.mixed q).X.toSchPseudofunctor
    let z := (a.principalProjection q).left
    let F := stableMapSlicePseudofunctor sY n
    let D := InducedCategory G.CoGrothendieck (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    ∀ (_hF : ∀ U, IsGroupoid (F.obj ⟨U⟩))
      (W : D ⥤ F.CoGrothendieck) (R : D ⥤ Scheme.{0})
      (χ : R ≅ inducedFunctor (map z).obj ⋙ forget G)
      (r : ∀ x, R.obj x ⟶ a.pair.quotient.left)
      (b : ∀ x, (W.obj x).base = Over.mk (r x))
      (_hb : ∀ {x y} (f : x ⟶ y), (W.map f).base.left ≫ (eqToHom (b y)).left =
        (eqToHom (b x)).left ≫ R.map f),
      ∃ Φ : G ⟶ sliceExtension F,
        ∃ chartIso : map (z ≫ Φ) ⋙ sliceExtensionTotalComparison F ≅ K ⋙ W,
          ∀ x, (chartIso.hom.app x).base.left ≫ (eqToHom (b (K.obj x))).left ≫
            χ.hom.app (K.obj x) =
            (sliceExtensionTotalComparisonProjection F).hom.app ((map (z ≫ Φ)).obj x) := by
  intro C G z F D K hF W R χ r b hb
  obtain ⟨i, hi⟩ := mixedChartBaseMark F W R _ χ r b hb
  obtain ⟨Φ, j, hj⟩ := relativeStableFamilyOfChart a q sY n hF K (Iso.refl _) W i
  refine ⟨Φ, j, fun x => ?_⟩
  have h := hj x
  rw [hi] at h
  exact h.trans (Category.comp_id _)

end HodgeAtoms
