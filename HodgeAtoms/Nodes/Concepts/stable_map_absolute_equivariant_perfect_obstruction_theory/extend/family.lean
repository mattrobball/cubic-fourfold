module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.chart
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.stable
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.extend.tests
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget mapCompIso)

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- An extension of a slice family along the image of a chart retains
the chart marking on the total category. -/
theorem sliceChartComparison {D : Type 1} [Category.{0} D] {S : D}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {C A G : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{0,1}}
    (z : C ⟶ G) (i : A ⟶ G) (p : C ⟶ A) (j : p ≫ i ≅ z)
    (hm : ∀ x, (map z).essImage ((map i).obj x))
    (extn : ∀ ψ : A ⟶ sliceExtension F,
      ∃ Φ : G ⟶ sliceExtension F, Nonempty (i ≫ Φ ≅ ψ)) :
    ∀ (_hF : ∀ U, IsGroupoid (F.obj ⟨U⟩))
      (K : C.CoGrothendieck ⥤ InducedCategory G.CoGrothendieck (map z).obj)
      (b : map z ≅ K ⋙ inducedFunctor (map z).obj)
      (W : InducedCategory G.CoGrothendieck (map z).obj ⥤ F.CoGrothendieck)
      (baseMark : W ⋙ totalProj F ≅ inducedFunctor (map z).obj ⋙ forget G),
      ∃ Φ : G ⟶ sliceExtension F,
        ∃ chartIso : map (z ≫ Φ) ⋙ sliceExtensionTotalComparison F ≅ K ⋙ W,
          ∀ x, (totalProj F).map (chartIso.hom.app x) ≫ baseMark.hom.app (K.obj x) =
            (sliceExtensionTotalComparisonProjection F).hom.app ((map (z ≫ Φ)).obj x) ≫
              (b.hom.app x).base := by
  intro hF K b W baseMark
  let b' := (mapCompIso p i).symm ≪≫ coGrothendieckMapIso j ≪≫ b
  obtain ⟨ψ, chartIso, he⟩ := stackMapFromInducedChart F hF z i p hm K b' W baseMark
  obtain ⟨Φ, ⟨e⟩⟩ := extn ψ
  let c : z ≫ Φ ≅ p ≫ ψ :=
    whiskerRightIso j.symm Φ ≪≫ α_ p i Φ ≪≫ whiskerLeftIso p e
  let t := coGrothendieckMapIso c ≪≫ mapCompIso p ψ
  let J := sliceExtensionTotalComparison F
  refine ⟨Φ, Functor.isoWhiskerRight t J ≪≫ Functor.associator _ _ _ ≪≫ chartIso, ?_⟩
  intro x
  have hb : (b'.hom.app x).base = (b.hom.app x).base := by
    simp [b', mapCompIso, coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.map]
  have ht : (t.hom.app x).base = 𝟙 x.base := by
    simp [t, mapCompIso, coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.map]
  have hn := (sliceExtensionTotalComparisonProjection F).hom.naturality (t.hom.app x)
  change (totalProj F).map (J.map (t.hom.app x)) ≫
      (sliceExtensionTotalComparisonProjection F).hom.app ((map ψ).obj ((map p).obj x)) =
    (sliceExtensionTotalComparisonProjection F).hom.app ((map (z ≫ Φ)).obj x) ≫
      (t.hom.app x).base at hn
  erw [ht, Category.comp_id] at hn
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Category.id_comp]
  erw [Functor.map_comp, Category.assoc, he, hb, ← Category.assoc, hn]

/-- A relative stable family on principal tests, functorial also for
arrows downstairs, gives a mixed family with the original base marking. -/
theorem relativeStableFamilyOfChart {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))))
    {Y : Scheme.{0}} (sY : Y ⟶ a.pair.quotient.left) (n : ℕ) :
    let C := (a.principalCover q).X.toSchPseudofunctor
    let G := (a.mixed q).X.toSchPseudofunctor
    let z := (a.principalProjection q).left
    let F := stableMapSlicePseudofunctor sY n
    ∀ (_hF : ∀ U, IsGroupoid (F.obj ⟨U⟩))
      (K : C.CoGrothendieck ⥤ InducedCategory G.CoGrothendieck (map z).obj)
      (b : map z ≅ K ⋙ inducedFunctor (map z).obj)
      (W : InducedCategory G.CoGrothendieck (map z).obj ⥤ F.CoGrothendieck)
      (baseMark : W ⋙ totalProj F ≅ inducedFunctor (map z).obj ⋙ forget G),
      ∃ Φ : G ⟶ sliceExtension F,
        ∃ chartIso : map (z ≫ Φ) ⋙ sliceExtensionTotalComparison F ≅ K ⋙ W,
          ∀ x, (totalProj F).map (chartIso.hom.app x) ≫ baseMark.hom.app (K.obj x) =
            (sliceExtensionTotalComparisonProjection F).hom.app ((map (z ≫ Φ)).obj x) ≫
              (b.hom.app x).base := by
  intro C G z F hF K b W baseMark
  obtain ⟨A, i, p, ⟨j⟩, hl, ⟨hff⟩, hm⟩ := principalCoverLiftableTests a q
  have : G.IsPrestack Scheme.fppfTopology := inferInstance
  exact sliceChartComparison F z i p j hm
    (fun ψ => extendRelativeStableFamily sY n i (fun U => hff _) ψ) hF K b W baseMark

end HodgeAtoms
