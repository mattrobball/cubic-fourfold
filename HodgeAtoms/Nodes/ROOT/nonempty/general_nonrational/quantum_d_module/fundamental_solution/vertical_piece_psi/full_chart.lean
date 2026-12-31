module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.scheme
import HodgeAtoms.Nodes.Concepts.slice_test_marking_structure_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget mapCompIso)

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A functor landing in the essential image of a fully faithful functor
lifts through it. -/
theorem verticalFullChartLiftThrough {𝒟 𝒜 𝒢 : Type*} [Category* 𝒟] [Category* 𝒜]
    [Category* 𝒢] {Ind : 𝒟 ⥤ 𝒢} {mi : 𝒜 ⥤ 𝒢} [mi.Full] [mi.Faithful]
    (hInd : ∀ x, mi.essImage (Ind.obj x)) :
    ∃ A' : 𝒟 ⥤ 𝒜, Nonempty (A' ⋙ mi ≅ Ind) :=
  ⟨Functor.essImage.liftFunctor Ind mi hInd,
    ⟨Functor.essImage.liftFunctorCompIso Ind mi hInd⟩⟩

/-- A lift through a fully faithful functor, followed by a lift of the
ambient functor through it, retracts. -/
theorem verticalFullChartRetract {C₀ 𝒜 𝒢 : Type*} [Category* C₀] [Category* 𝒜]
    [Category* 𝒢] {F : C₀ → 𝒢} {A' : InducedCategory 𝒢 F ⥤ 𝒜} {mi : 𝒜 ⥤ 𝒢}
    {L : 𝒜 ⥤ InducedCategory 𝒢 F}
    (e : L ⋙ inducedFunctor F ≅ mi) (eA' : A' ⋙ mi ≅ inducedFunctor F) :
    ∃ j : A' ⋙ L ≅ 𝟭 (InducedCategory 𝒢 F), ∀ x, (j.hom.app x).hom =
      e.hom.app (A'.obj x) ≫ eA'.hom.app x := by
  let d : (A' ⋙ L) ⋙ inducedFunctor F ≅ (𝟭 (InducedCategory 𝒢 F)) ⋙
      inducedFunctor F :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft A' e ≪≫ eA' ≪≫
      (Functor.leftUnitor _).symm
  let j : A' ⋙ L ≅ 𝟭 (InducedCategory 𝒢 F) :=
    ((fullyFaithfulInducedFunctor F).whiskeringRight (InducedCategory 𝒢 F)).preimageIso d
  refine ⟨j, fun x => ?_⟩
  change d.hom.app x = _
  simp [d]

/-- A chain of whiskered comparison isomorphisms exists whose components
are the composites of the components of its factors. -/
theorem verticalFullChartChain {𝒟 𝒜 𝒢 𝒮 ℱ : Type*} [Category* 𝒟] [Category* 𝒜]
    [Category* 𝒢] [Category* 𝒮] [Category* ℱ]
    {Ind : 𝒟 ⥤ 𝒢} {A' : 𝒟 ⥤ 𝒜} {mi : 𝒜 ⥤ 𝒢} {mapΦ : 𝒢 ⥤ 𝒮} {Jc : 𝒮 ⥤ ℱ}
    {mapψ : 𝒜 ⥤ 𝒮} {L : 𝒜 ⥤ 𝒟} {W : 𝒟 ⥤ ℱ}
    (eA' : A' ⋙ mi ≅ Ind) (m1 : mi ⋙ mapΦ ≅ mapψ) (t : mapψ ⋙ Jc ≅ L ⋙ W)
    (jA' : A' ⋙ L ≅ 𝟭 𝒟) :
    ∃ j : Ind ⋙ mapΦ ⋙ Jc ≅ W, ∀ x : 𝒟, j.hom.app x =
      Jc.map (mapΦ.map (eA'.inv.app x)) ≫ Jc.map (m1.hom.app (A'.obj x)) ≫
        t.hom.app (A'.obj x) ≫ W.map (jA'.hom.app x) := by
  refine ⟨Functor.isoWhiskerRight eA'.symm (mapΦ ⋙ Jc) ≪≫
    Functor.isoWhiskerLeft A' (Functor.isoWhiskerRight m1 Jc) ≪≫
    Functor.isoWhiskerLeft A' t ≪≫
    Functor.isoWhiskerRight jA' W ≪≫
    Functor.leftUnitor W, fun x => ?_⟩
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Iso.symm_hom, Functor.comp_map, Functor.id_obj,
    Functor.comp_obj, Category.comp_id]

/-- The component of the comparison for a composite strong transformation
is vertical. -/
theorem verticalFullChartMapCompBase {𝒮 : Type*} [Category* 𝒮]
    {P Q R : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0,1}} {γ : P ⟶ R}
    (α : P ⟶ Q) (β : Q ⟶ R) (e : α ≫ β ≅ γ) (y : P.CoGrothendieck) :
    (((mapCompIso α β).symm ≪≫ coGrothendieckMapIso e).hom.app y).base =
      𝟙 y.base := by
  simp [mapCompIso, coGrothendieckMapIso_hom_app, Pseudofunctor.CoGrothendieck.map]

/-- The base components of an isomorphism and its inverse compose to the
identity. -/
theorem verticalFullChartInvBaseComp {𝒟 𝒮 : Type*} [Category* 𝒟] [Category* 𝒮]
    {G' : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0,1}} {𝒜 : Type*} [Category* 𝒜]
    {Ind : 𝒟 ⥤ G'.CoGrothendieck} {A' : 𝒟 ⥤ 𝒜} {mi : 𝒜 ⥤ G'.CoGrothendieck}
    (eA' : A' ⋙ mi ≅ Ind) (x : 𝒟) :
    (eA'.inv.app x).base ≫ (eA'.hom.app x).base = 𝟙 (Ind.obj x).base := by
  simp [← Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]

/-- The component of the associator-whiskered marking composite is the
marking followed by the base of the lift comparison. -/
theorem verticalFullChartNuApp {𝒜 𝒟 ℱ 𝒢 𝒯 : Type*} [Category* 𝒜] [Category* 𝒟]
    [Category* ℱ] [Category* 𝒢] [Category* 𝒯]
    {L : 𝒜 ⥤ 𝒟} {W : 𝒟 ⥤ ℱ} {tot : ℱ ⥤ 𝒯} {Ind : 𝒟 ⥤ 𝒢} {forget𝒢 : 𝒢 ⥤ 𝒯}
    {mi : 𝒜 ⥤ 𝒢} (μ : W ⋙ tot ≅ Ind ⋙ forget𝒢) (e : L ⋙ Ind ≅ mi) (y : 𝒜) :
    ((Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L μ ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e forget𝒢).hom.app y) =
      μ.hom.app (L.obj y) ≫ forget𝒢.map (e.hom.app y) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Iso.symm_hom, Functor.associator_inv_app, Functor.id_obj,
    Functor.comp_obj, Category.id_comp, Category.comp_id]

/-- Extend a chart diagram while retaining its comparison on every arrow between
chart images, including arrows changing the chosen section. -/
theorem verticalFullChart {r : ℕ} {v d : ℤ}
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
    let D := InducedCategory G.CoGrothendieck (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    ∀ (_hF : ∀ U, IsGroupoid (F.obj ⟨U⟩))
      (W : D ⥤ F.CoGrothendieck)
      (μ : W ⋙ totalProj F ≅ inducedFunctor (map z).obj ⋙ forget G)
      (_hr : ∀ x : C.CoGrothendieck, (W.obj (K.obj x)).base.hom =
        μ.hom.app (K.obj x) ≫ x.fiber.snd.down.as ≫ a.pair.torsorObject.π.left),
      ∃ Φ : G ⟶ sliceExtension F,
        Nonempty ((Φ ≫ sliceToBase F) ≅ (StackOver.twoFibreProductSnd q a.classifying).left) ∧
        ∃ j : inducedFunctor (map z).obj ⋙ map Φ ⋙ sliceExtensionTotalComparison F ≅ W,
          ∀ x : D, (j.hom.app x).base.left ≫ μ.hom.app x =
            (sliceExtensionTotalComparisonProjection F).hom.app
              ((map Φ).obj ((inducedFunctor (map z).obj).obj x)) := by
  intro C G z F D K hF W μ hr
  obtain ⟨A, i, p, ⟨jpi⟩, hl, ⟨hff⟩, hm⟩ := principalCoverLiftableTests a q
  haveI : G.IsPrestack Scheme.fppfTopology := inferInstance
  haveI : i.IsLocallyEssSurj Scheme.zariskiTopology := hl
  obtain ⟨L, e, _hjL⟩ := inducedDiagramOnImage (map z) (map i) hm
  let ν : (L ⋙ W) ⋙ totalProj F ≅ forget A :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L μ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (forget G)
  obtain ⟨ψ, t, ht⟩ := stackMapFromSliceTestDiagram F hF (L ⋙ W) ν
  obtain ⟨Φ, ⟨eΦ⟩⟩ := extendRelativeStableFamily sY n i (fun U => hff _) ψ
  let m1 : map i ⋙ map Φ ≅ map ψ :=
    (mapCompIso i Φ).symm ≪≫ coGrothendieckMapIso eΦ
  haveI : (map i).Full :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.full_map i
      (fun a => (hff a).full) (fun a => (hff a).faithful)
  haveI : (map i).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map i
      (fun a => (hff a).faithful)
  have hInd : ∀ x : D, (map i).essImage ((inducedFunctor (map z).obj).obj x) := by
    intro x
    let S : map p ⋙ map i ≅ map z :=
      (mapCompIso p i).symm ≪≫ coGrothendieckMapIso jpi
    exact ⟨(map p).obj x, ⟨asIso (S.hom.app x)⟩⟩
  obtain ⟨A', ⟨eA'⟩⟩ := verticalFullChartLiftThrough hInd
  obtain ⟨jA', hjA'⟩ := verticalFullChartRetract e eA'
  obtain ⟨jFull, hx⟩ := verticalFullChartChain eA' m1 t jA'
  have hgoal : ∀ x : D, (jFull.hom.app x).base.left =
      (totalProj F).map (jFull.hom.app x) := fun x => rfl
  have hprop : ∀ x : D, (jFull.hom.app x).base.left ≫ μ.hom.app x =
      (sliceExtensionTotalComparisonProjection F).hom.app
        ((map Φ).obj ((inducedFunctor (map z).obj).obj x)) := by
    intro x
    have hv : ν.hom.app (A'.obj x) =
        μ.hom.app (L.obj (A'.obj x)) ≫ (e.hom.app (A'.obj x)).base :=
      verticalFullChartNuApp μ e (A'.obj x)
    have ht' := ht (A'.obj x)
    rw [hv] at ht'
    have hμ := μ.hom.naturality (jA'.hom.app x)
    change (totalProj F).map (W.map (jA'.hom.app x)) ≫ μ.hom.app x =
      μ.hom.app (L.obj (A'.obj x)) ≫ (jA'.hom.app x).hom.base at hμ
    have hvbase : (m1.hom.app (A'.obj x)).base = 𝟙 (A'.obj x).base :=
      verticalFullChartMapCompBase i Φ eΦ (A'.obj x)
    have hJpv := (sliceExtensionTotalComparisonProjection F).hom.naturality
      (m1.hom.app (A'.obj x))
    change (totalProj F).map
        ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))) ≫
        (sliceExtensionTotalComparisonProjection F).hom.app
          ((map ψ).obj (A'.obj x)) =
      (sliceExtensionTotalComparisonProjection F).hom.app
        ((map Φ).obj ((map i).obj (A'.obj x))) ≫
        (m1.hom.app (A'.obj x)).base at hJpv
    rw [hvbase] at hJpv
    have hJpv' : (totalProj F).map
        ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))) ≫
        (sliceExtensionTotalComparisonProjection F).hom.app
          ((map ψ).obj (A'.obj x)) =
      (sliceExtensionTotalComparisonProjection F).hom.app
        ((map Φ).obj ((map i).obj (A'.obj x))) :=
      hJpv.trans (Category.comp_id _)
    have hJpu := (sliceExtensionTotalComparisonProjection F).hom.naturality
      ((map Φ).map (eA'.inv.app x))
    change (totalProj F).map
        ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))) ≫
        (sliceExtensionTotalComparisonProjection F).hom.app
          ((map Φ).obj ((map i).obj (A'.obj x))) =
      (sliceExtensionTotalComparisonProjection F).hom.app
        ((map Φ).obj ((inducedFunctor (map z).obj).obj x)) ≫
        ((map Φ).map (eA'.inv.app x)).base at hJpu
    have hubase : ((map Φ).map (eA'.inv.app x)).base = (eA'.inv.app x).base := rfl
    rw [hubase] at hJpu
    have hbaseeq : (eA'.inv.app x).base ≫ (eA'.hom.app x).base =
        𝟙 ((inducedFunctor (map z).obj).obj x).base :=
      verticalFullChartInvBaseComp eA' x
    calc (jFull.hom.app x).base.left ≫ μ.hom.app x
        = (totalProj F).map (jFull.hom.app x) ≫ μ.hom.app x := by
          rw [hgoal x]
      _ = (totalProj F).map
            ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))) ≫
            (totalProj F).map
              ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))) ≫
            (totalProj F).map (t.hom.app (A'.obj x)) ≫
            (totalProj F).map (W.map (jA'.hom.app x)) ≫ μ.hom.app x := by
          rw [hx x]
          simp only [Functor.map_comp, Category.assoc]
      _ = (totalProj F).map
            ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))) ≫
            (totalProj F).map
              ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))) ≫
            (totalProj F).map (t.hom.app (A'.obj x)) ≫
            μ.hom.app (L.obj (A'.obj x)) ≫ (jA'.hom.app x).hom.base := by
          rw [hμ]
      _ = (totalProj F).map
            ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))) ≫
            (totalProj F).map
              ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))) ≫
            (totalProj F).map (t.hom.app (A'.obj x)) ≫
            μ.hom.app (L.obj (A'.obj x)) ≫ (e.hom.app (A'.obj x)).base ≫
            (eA'.hom.app x).base := by
          rw [hjA' x]
          simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
            Category.assoc]
      _ = (totalProj F).map
            ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))) ≫
            (totalProj F).map
              ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))) ≫
            (sliceExtensionTotalComparisonProjection F).hom.app
              ((map ψ).obj (A'.obj x)) ≫ (eA'.hom.app x).base := by
          rw [← Category.assoc (μ.hom.app (L.obj (A'.obj x)))
              ((e.hom.app (A'.obj x)).base) ((eA'.hom.app x).base),
            ← Category.assoc ((totalProj F).map (t.hom.app (A'.obj x)))
              (μ.hom.app (L.obj (A'.obj x)) ≫ (e.hom.app (A'.obj x)).base)
              ((eA'.hom.app x).base),
            ht']
      _ = (totalProj F).map
            ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))) ≫
            (sliceExtensionTotalComparisonProjection F).hom.app
              ((map Φ).obj ((map i).obj (A'.obj x))) ≫ (eA'.hom.app x).base := by
          rw [← Category.assoc
              ((totalProj F).map
                ((sliceExtensionTotalComparison F).map (m1.hom.app (A'.obj x))))
              ((sliceExtensionTotalComparisonProjection F).hom.app
                ((map ψ).obj (A'.obj x)))
              ((eA'.hom.app x).base),
            hJpv']
      _ = (sliceExtensionTotalComparisonProjection F).hom.app
              ((map Φ).obj ((inducedFunctor (map z).obj).obj x)) ≫
            (eA'.inv.app x).base ≫ (eA'.hom.app x).base := by
          rw [← Category.assoc
              ((totalProj F).map
                ((sliceExtensionTotalComparison F).map ((map Φ).map (eA'.inv.app x))))
              ((sliceExtensionTotalComparisonProjection F).hom.app
                ((map Φ).obj ((map i).obj (A'.obj x))))
              ((eA'.hom.app x).base),
            hJpu]
          rw [Category.assoc]
      _ = (sliceExtensionTotalComparisonProjection F).hom.app
            ((map Φ).obj ((inducedFunctor (map z).obj).obj x)) := by
          rw [hbaseeq]
          apply Category.comp_id
  have hbase : Nonempty ((Φ ≫ sliceToBase F) ≅
      (StackOver.twoFibreProductSnd q a.classifying).left) := by
    let jK : (K ⋙ inducedFunctor (map z).obj ⋙ map Φ) ⋙
        sliceExtensionTotalComparison F ≅ K ⋙ W :=
      Functor.isoWhiskerLeft K jFull
    let θK : (K ⋙ W) ⋙ totalProj F ≅
        (K ⋙ inducedFunctor (map z).obj ⋙ map Φ) ⋙ forget (sliceExtension F) :=
      Functor.isoWhiskerLeft K μ
    have hθ : ∀ x : C.CoGrothendieck, θK.hom.app x = μ.hom.app (K.obj x) := by
      intro x
      simp [θK]
    have hKprop : ∀ x : C.CoGrothendieck,
        (totalProj F).map (jK.hom.app x) ≫ θK.hom.app x =
          (sliceExtensionTotalComparisonProjection F).hom.app
            ((K ⋙ inducedFunctor (map z).obj ⋙ map Φ).obj x) := by
      intro x
      rw [hθ x]
      have hxK := hprop (K.obj x)
      rw [hgoal (K.obj x)] at hxK
      exact hxK
    have hslice := sliceTestMarkingStructureMorphism F
      (K ⋙ inducedFunctor (map z).obj ⋙ map Φ) (K ⋙ W) jK θK hKprop
    apply goodPairPrincipalProjection_scheme_ext a q (Φ ≫ sliceToBase F)
    intro x
    apply (cancel_epi (θK.hom.app x)).mp
    refine (hslice x).trans ?_
    rw [hθ x, ← Category.assoc]
    exact hr x
  exact ⟨Φ, hbase, jFull, hprop⟩

end HodgeAtoms
