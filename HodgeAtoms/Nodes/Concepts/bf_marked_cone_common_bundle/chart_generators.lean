module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_sections

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_value
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_membership
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_orbit
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp.is_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell_reverse
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.pair_orbit
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.square_evaluation
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_comparison
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section.picard.value.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section.picard.witness.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

local notation "sec(" Z "," W "," L "," t "," Y "," i "," x "," m ")" =>
  (((CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso L 1).inv.app Y ≫
    (hOne(W)).map (Iso.hom i)).val.app (op ((pt(W)).obj x))
    (((t) ((hOne(Z)).obj Y)).hom.app (op x) m))

local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)
local notation "pic(" Z "," K ")" => (dmStackDualPicard (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) K)
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
structure IsMarkedChartImage (A : RelativeDmCotangentPresentation p.left) (Z : MarkedConeSlice X)
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(Z)).obj ((dx(Z,hX)).obj (op cot(A,hX,hB)))).val.obj (op ((pt(Z)).obj x)) → Prop) : Prop where
  realizes :
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
    let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
    let f := Z.e.hom ≫ p.left
    ∃ (a : SmoothAtlas B.X.toSchPseudofunctor)
      (A' : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) f),
    let K := A'.cotangentObject Z.hM.1 hB.1
    let D := (du(Z)).obj (op K)
    let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A A').val
    ∃ (charts : CotangentNormalSheafCharts (X := (sl(Z)).X) (S := B.X) f (sl(Z)).toBase)
      (incl : RelativeConeLocalInclusions charts)
      (Krep : CochainComplex (mods(Z)) ℤ)
      (rep : picardStackOfComplex J ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep) ⟶ pic(Z,K))
      (normal : charts.normal.toSchPseudofunctor.CoGrothendieck ≌ (pic(Z,K)).CoGrothendieck),
      IsChosenRepresentativeMap Z.F Z.hF Z.hStk Z.site Z.hM.1 K Krep rep ∧
      (∀ c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) f,
        RealizesConeChartPicardComparison hB.1 Z.F Z.hF Z.hStk Z.site f Z.hM.1 a A' charts c Krep rep normal.functor) ∧
      Nonempty (normal.functor ⋙ Pseudofunctor.CoGrothendieck.forget (pic(Z,K)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map charts.projection ⋙ sliceExtensionTotalComparison Z.F) ∧
      ∃ hN : IsPicardStackOf (U.mapDerivedCategory.obj D) (pic(Z,K)),
        ∀ x m, R x m ↔
          ∃ (c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) f) (T : Scheme.{0}),
          letI := c.isClosedImmersion
          ∃ t : T ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
              (op (⟨(Scheme.Hom.conormal c.i).obj, charts.conormalQC c⟩ : QuasicoherentSheaf c.U))).X).left,
          let r := ((charts.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((charts.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (incl.j c).φ).prop ⟨op T⟩ r ∧
          let z := normal.functor.obj ⟨T, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} charts.projection
            c.toSource).app ⟨op T⟩).toFunctor.obj r⟩
          ∃ (ρ : z.base ≅ (pt(Z)).obj x) (u : ((hOne(Z)).obj D).val.obj (op ((pt(Z)).obj x))),
            picardPointClass _ hN z =
              ((DerivedCategory.homologyFunctor _ 1).obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
                (((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app D).hom.app (op ((pt(Z)).obj x)) u) ∧
            ((hOne(Z)).map ((du(Z)).map d.op)).val.app (op ((pt(Z)).obj x)) u = m


local notation "out(" Z "," A "," h "," g ")" =>
  ((hOne(Z)).obj ((dx(Z,h)).obj (op cot(A,h,g)))).val.presheaf
local notation "chartsOf(" Z "," p ")" =>
  CotangentNormalSheafCharts (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left) (sl(Z)).toBase
local notation "chartOf(" Z "," p ")" =>
  RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) ((MarkedConeSlice.e Z).hom ≫ (p).left)
local notation "values(" Z "," p "," A "," h "," g ")" =>
  ∀ c : chartOf(Z,p), ∀ T : Scheme.{0},
    letI := c.isClosedImmersion
    (T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left) →
      Σ U : AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck, (out(Z,A,h,g)).obj (op U)

set_option backward.isDefEq.respectTransparency false in
structure MarkedChartSections (A : RelativeDmCotangentPresentation p.left) (Z : MarkedConeSlice X)
    (charts : chartsOf(Z,p)) (v : values(Z,p,A,hX,hB)) : Prop where
  realizes :
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
    let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
    let f := Z.e.hom ≫ p.left
    ∃ (a : SmoothAtlas B.X.toSchPseudofunctor)
      (A' : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) f),
    let K := A'.cotangentObject Z.hM.1 hB.1
    let D := (du(Z)).obj (op K)
    let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A A').val
    ∃ (Krep : CochainComplex (mods(Z)) ℤ)
      (rep : picardStackOfComplex J ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep) ⟶ pic(Z,K))
      (normal : charts.normal.toSchPseudofunctor.CoGrothendieck ≌ (pic(Z,K)).CoGrothendieck),
      IsChosenRepresentativeMap Z.F Z.hF Z.hStk Z.site Z.hM.1 K Krep rep ∧
      (∀ c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) f,
        RealizesConeChartPicardComparison hB.1 Z.F Z.hF Z.hStk Z.site f Z.hM.1 a A' charts c Krep rep normal.functor) ∧
      Nonempty (normal.functor ⋙ Pseudofunctor.CoGrothendieck.forget (pic(Z,K)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map charts.projection ⋙ sliceExtensionTotalComparison Z.F) ∧
      ∃ hN : IsPicardStackOf (U.mapDerivedCategory.obj D) (pic(Z,K)),
        ∀ (c : chartOf(Z,p)) (T : Scheme.{0}),
          letI := c.isClosedImmersion
          ∀ t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left,
          let r := ((charts.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((charts.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          let z := normal.functor.obj ⟨T, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} charts.projection
            c.toSource).app ⟨op T⟩).toFunctor.obj r⟩
          v c T t =
            ⟨z.base, ((hOne(Z)).map ((du(Z)).map d.op)).val.app (op z.base)
              (((U.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app D).hom.app (op z.base)
                (picardPointClass _ hN z))⟩

set_option backward.isDefEq.respectTransparency false in
theorem markedChartSectionsExist (A : RelativeDmCotangentPresentation p.left) (Z : MarkedConeSlice X)
    (R) (hR : IsMarkedChartImage hX hB p A Z R) :
    ∃ (charts : chartsOf(Z,p)) (incl : RelativeConeLocalInclusions charts)
      (v : values(Z,p,A,hX,hB)), MarkedChartSections hX hB p A Z charts v ∧
        ∀ x m, R x m ↔
          ∃ (c : chartOf(Z,p)) (T : Scheme.{0}),
          letI := c.isClosedImmersion
          ∃ t : T ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
              (op (⟨(Scheme.Hom.conormal c.i).obj, charts.conormalQC c⟩ : QuasicoherentSheaf c.U))).X).left,
          let r := ((charts.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((charts.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (incl.j c).φ).prop ⟨op T⟩ r ∧
          ∃ ρ : (v c T t).1 ≅ (pt(Z)).obj x,
            (out(Z,A,hX,hB)).map ρ.inv.op (v c T t).2 = m := by
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  obtain ⟨a,A',charts,incl,Krep,rep,normal,hr,hc,hn,hN,H⟩ := hR.realizes
  let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
  let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let f := Z.e.hom ≫ p.left
  let K := A'.cotangentObject Z.hM.1 hB.1
  let D := (du(Z)).obj (op K)
  let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
    (𝟙 B.X.toSchPseudofunctor)
    (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
      (b := B.X.toSchPseudofunctor) f).symm A A').val
  let v : values(Z,p,A,hX,hB) := fun c T =>
    letI := c.isClosedImmersion
    fun t =>
      let r := ((charts.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
        (((charts.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
      let z := normal.functor.obj ⟨T, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} charts.projection
        c.toSource).app ⟨op T⟩).toFunctor.obj r⟩
      ⟨z.base, ((hOne(Z)).map ((du(Z)).map d.op)).val.app (op z.base)
        (((U.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app D).hom.app (op z.base)
          (picardPointClass _ hN z))⟩
  refine ⟨charts,incl,v,⟨a,A',Krep,rep,normal,hr,hc,hn,hN,fun _ _ _ => rfl⟩,?_⟩
  intro x m
  refine (H x m).trans ?_
  refine exists_congr fun c => exists_congr fun T => ?_
  let := c.isClosedImmersion
  refine exists_congr fun t => and_congr_right fun _ => ?_
  let V := SheafOfModules.forget.{1} (ringCatSheaf ringF(Z)) ⋙
    PresheafOfModules.toPresheaf (ringCatSheaf ringF(Z)).obj
  exact markedChartValue
    ((sheafToPresheaf J AddCommGrpCat.{1}).mapIso
      ((U.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app D))
    (V.map ((hOne(Z)).map ((du(Z)).map d.op))) (U := (v c T t).1) (V := (pt(Z)).obj x)
    (picardPointClass _ hN _) m


local notation "carries(" Z₁ "," Z₂ "," p₀ "," v₁ "," v₂ "," η "," A₀ "," h "," g ")" =>
  ∃ (e : Bicategory.Equivalence (sl(Z₁)).X.toSchPseudofunctor (sl(Z₂)).X.toSchPseudofunctor)
    (a : @CategoryTheory.Iso ((sl(Z₁)).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory (F := (sl(Z₁)).X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
      ((MarkedConeSlice.e Z₁).hom ≫ (p₀).left)
      (Pseudofunctor.StrongTrans.vcomp e.hom ((MarkedConeSlice.e Z₂).hom ≫ (p₀).left))),
  ∀ c : chartOf(Z₁,p₀),
    let l : (schemeStack c.U).toSchPseudofunctor ⟶ (sl(Z₁)).X.toSchPseudofunctor := c.toSource
    let w : (sl(Z₂)).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := (MarkedConeSlice.e Z₂).hom ≫ (p₀).left
    let d : chartOf(Z₂,p₀) :=
      { U := c.U
        toSource := l ≫ e.hom
        etale := (isRepresentableWith_vcomp_equivalence_hom_iff _ e c.toSource).mp c.etale
        P := c.P
        toTarget := c.toTarget
        smooth := c.smooth
        i := c.i
        isClosedImmersion := c.isClosedImmersion
        overTarget := c.overTarget ≪≫ Bicategory.whiskerLeftIso l a ≪≫ (α_ l e.hom w).symm }
    letI := c.isClosedImmersion
    ∀ (T : Scheme.{0}) (t : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left),
      ∃ (x : X.X.toSchPseudofunctor.CoGrothendieck)
        (r : (v₁ c T t).1 ≅ (pt(Z₁)).obj x) (s : (v₂ d T t).1 ≅ (pt(Z₂)).obj x),
        (η).app (op x) ((out(Z₁,A₀,h,g)).map r.inv.op (v₁ c T t).2) =
          (out(Z₂,A₀,h,g)).map s.inv.op (v₂ d T t).2

set_option backward.isDefEq.respectTransparency false in
theorem markedChartSectionsMap (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (I : RelativeConeLocalInclusions M) (J : RelativeConeLocalInclusions N)
    (v : values(Z,p,A,hX,hB)) (w : values(W,p,A,hX,hB))
    (η : (pt(Z)).op ⋙ out(Z,A,hX,hB) ⟶ (pt(W)).op ⋙ out(W,A,hX,hB))
    (H : carries(Z,W,p,v,w,η,A,hX,hB))
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, (out(Z,A,hX,hB)).obj (op ((pt(Z)).obj x)) → Prop)
    (S : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, (out(W,A,hX,hB)).obj (op ((pt(W)).obj x)) → Prop)
    (hR : ∀ x m, R x m ↔
          ∃ (c : chartOf(Z,p)) (T : Scheme.{0}),
          letI := c.isClosedImmersion
          ∃ t : T ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
              (op (⟨(Scheme.Hom.conormal c.i).obj, M.conormalQC c⟩ : QuasicoherentSheaf c.U))).X).left,
          let r := ((M.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((M.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (I.j c).φ).prop ⟨op T⟩ r ∧
          ∃ ρ : (v c T t).1 ≅ (pt(Z)).obj x,
            (out(Z,A,hX,hB)).map ρ.inv.op (v c T t).2 = m)
    (hS : ∀ x m, S x m ↔
          ∃ (c : chartOf(W,p)) (T : Scheme.{0}),
          letI := c.isClosedImmersion
          ∃ t : T ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
              (op (⟨(Scheme.Hom.conormal c.i).obj, N.conormalQC c⟩ : QuasicoherentSheaf c.U))).X).left,
          let r := ((N.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((N.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (J.j c).φ).prop ⟨op T⟩ r ∧
          ∃ ρ : (w c T t).1 ≅ (pt(W)).obj x,
            (out(W,A,hX,hB)).map ρ.inv.op (w c T t).2 = m) :
    ∀ x m, R x m → S x (η.app (op x) m) := by
  have : (Pseudofunctor.CoGrothendieck.map Z.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence Z.e.inv (fun a => by
      rw [← Z.e.appEquivalence_inverse a]
      infer_instance)
  have : (pt(Z)).IsEquivalence := pointsToBigFlat_isEquivalence Z.F (X := X.X) Z.e.inv
    (by infer_instance)
  obtain ⟨e,a,H⟩ := H
  intro x m hm
  obtain ⟨c,T,t,hc,ρ,rfl⟩ := (hR x m).mp hm
  let := c.isClosedImmersion
  exact by
    let l : (schemeStack c.U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor := c.toSource
    let q : (sl(W)).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := (MarkedConeSlice.e W).hom ≫ (p).left
    let d : chartOf(W,p) :=
      { U := c.U
        toSource := l ≫ e.hom
        etale := (isRepresentableWith_vcomp_equivalence_hom_iff _ e c.toSource).mp c.etale
        P := c.P
        toTarget := c.toTarget
        smooth := c.smooth
        i := c.i
        isClosedImmersion := c.isClosedImmersion
        overTarget := c.overTarget ≪≫ Bicategory.whiskerLeftIso l a ≪≫ (α_ l e.hom q).symm }
    have ht := (markedAtlasMembership I J e a c T t).mp hc
    refine (hS x _).mpr ⟨d,T,t,ht,?_⟩
    exact markedChartOrbit (pt(Z)) (pt(W)) η (v c T t).2 (w d T t).2 (H c T t) x ρ

local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "J(" Z ")" => ((AsSmall.down : C(Z) ⥤ _).inducedTopology
  (@StackBigFlatSite.siteTopology _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T))
    (MarkedConeSlice.site Z)))
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))

open MonoidalCategory
local notation "fl(" Z ")" => Sheaf.ringedToposTotalLeftPullback
  (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor) ringF(Z) topos(Z)

set_option backward.isDefEq.respectTransparency false in
theorem markedChartToFlatSection (A : RelativeDmCotangentPresentation p.left)
    (Z : MarkedConeSlice X) (M : chartsOf(Z,p)) (v : values(Z,p,A,hX,hB))
    (hv : MarkedChartSections hX hB p A Z M v) (c : chartOf(Z,p)) (D : Scheme.{0}) :
    letI := c.isClosedImmersion
    ∀ (t : D ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op c.i.conormal)).X.left),
    ∃ (x : Σ T : C(Z), (out(Z,A,hX,hB)).obj (op T)) (i : (v c D t).1 ≅ x.1),
      MarkedFlatChartSection hX hB p A Z M c D t x ∧
      (v c D t).2 = (out(Z,A,hX,hB)).map i.hom.op x.2 := by
  refine @fun t => ?_
  refine hv.realizes.elim fun a ha => ha.elim fun A' hA => hA.elim fun Krep h =>
    h.elim fun rep h => h.elim fun normal h => ?_
  refine h.2.2.2.elim fun hN hval => ?_
  have witness := markedChartFlatValue hX hB p A Z M c a A' Krep rep normal h.1 (h.2.1 c) hN D t
  exact markedRoofSectionWitness Z.F Z.hF Z.hStk Z.site Z.hM.1
    (A'.cotangentObject Z.hM.1 hB.1) ((dx(Z,hX)).obj (op cot(A,hX,hB)))
    _ hN _ (MarkedFlatChartSection hX hB p A Z M c D t) (v c D t) witness (hval c D t)

set_option backward.isDefEq.respectTransparency false in
theorem markedChartNormalizedValue (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (v : values(Z,p,A,hX,hB)) (w : values(W,p,A,hX,hB))
    (hv : MarkedChartSections hX hB p A Z M v) (hw : MarkedChartSections hX hB p A W N w) 
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  ∀ [hL : L.IsEquivalence] [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence],
  let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
  ∀ (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ L),
    IsIso φ.structureMap →
    ∀ he : (∀ V z, φ.structureMap.hom.app V z =
      a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)),
    (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
      HEq (U₀.map (adj.homEquiv M (L.obj M)
        (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (L.obj M))
        (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M)))) →
  let r := W.e.trans Z.e.symm
  let hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
  let l₀ : r.hom ≫ Z.e.hom ≅ W.e.hom :=
    (α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
      (ρ_ W.e.hom)
  let sq := (markedChartSquareEvaluation Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).choose
  let P := dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1
  let Q := dmStackDerivedPullback W.e.hom hX.1 W.hM.1
  let G := Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ
  let θ := ringedToposDerivedPullbackSquareIso
    (inducedEtaleRingedToposMorphism r.hom Z.hM.1 W.hM.1) φ topos(Z) topos(W) sq
  let τ := (dmDerivedPullbackCompIso (X := X.X) (Y := (sl(Z)).X) (Z := (sl(W)).X)
      Z.e.hom r.hom hX.1 Z.hM.1 W.hM.1).symm ≪≫
    dmEtaleDerivedTwoMorphism (X := X.X) (Y := (sl(W)).X) (f := r.hom ≫ Z.e.hom)
      (g := W.e.hom) hX.1 W.hM.1 l₀
  let K₀ := cot(A,hX,hB)
  let M₀ := P ⋙ fl(Z)
  let N₀ := Q ⋙ fl(W)
  ∀ c : M₀ ⋙ G ≅ N₀,
    c.hom.app K₀ = θ.hom.app (P.obj K₀) ≫
      (fl(W)).map ((eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X)
        r.hom Z.hM.1 W.hM.1)).inv.app (P.obj K₀) ≫ τ.hom.app K₀) →
  letI := derived_monoidal_structure ringF(Z)
  letI := derived_monoidal_structure ringF(W)
  letI := derived_symmetric_monoidal_tensor ringF(Z)
  letI := derived_symmetric_monoidal_tensor ringF(W)
  letI := derivedSheafMonoidalClosedData ringF(Z)
  letI := derivedSheafMonoidalClosedData ringF(W)
  letI : G.Braided := Sheaf.pullback_symmetric_monoidal _ _ φ
  let D₀ := dx(Z,hX)
  let E₀ := dx(W,hX)
  let U := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(Z))))
  let V := MonoidalClosed.internalHom.flip.obj (𝟙_ (DerivedCategory (mods(W))))
  letI : (Sheaf.modulePullback ringF(Z) ringF(W) φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso ringF(Z) ringF(W) φ).choose
  ∀ (δ : G ≅ L.mapDerivedCategory) (i : D₀ ⋙ L.mapDerivedCategory ≅ E₀)
      (hD : D₀ = M₀.op ⋙ U) (hE : E₀ = N₀.op ⋙ V),
    (∀ K : CochainComplex (mods(Z)) ℤ, δ.hom.app (DerivedCategory.Q.obj K) =
      (Sheaf.ringedToposPullbackCochainComparison ringF(Z) ringF(W) φ).app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex β.hom (ComplexShape.up ℤ)).app K) ≫
          L.mapDerivedCategoryFactors.inv.app K) →
    i.hom.app (op K₀) ≫ (eqToIso hE).hom.app (op K₀) =
      δ.inv.app (D₀.obj (op K₀)) ≫ G.map ((eqToIso hD).hom.app (op K₀)) ≫
        monoidalInternalDualComparison G (M₀.obj K₀) ≫ V.map (c.inv.app K₀).op →
    let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
    let T := (dx(W,hX)).obj (op cot(A,hX,hB))
    let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
        (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
    ∀ (D : Scheme.{0}) (t : D ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op m.conormal)).X.left),
      let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
      let x := v c D t
      let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
      let y := w c' D t
      ∃ k : R.obj y.1 ≅ x.1,
        j.hom.val.app (op y.1) ((out(Z,A,hX,hB)).map k.hom.op x.2) = y.2 := by
  intro u L hL hs U₀ φ e β hφ he hβ r hg l₀ sq P Q G θ τ K₀ M₀ N₀ c hc
  intro D₀ E₀ U V δ i hD hE hδ hi Y T j
  intro A₀ P₀ l l' el el' g sm m o d d' α hα D t C₁ x C₂ y
  have := o
  obtain ⟨x',ix,hx,ex⟩ := markedChartToFlatSection hX hB p A Z M v hv C₁ D t
  obtain ⟨y',iy,hy,ey⟩ := markedChartToFlatSection hX hB p A W N w hw C₂ D t
  obtain ⟨k,hk⟩ := markedFlatSectionComparison hX hB p A Z W M N R post dense b a hb
    φ e β hφ he hβ c hc δ i hD hE hδ hi A₀ P₀ l l' el el' g sm m d d' α hα D t x' y' hx hy
  let w₀ := R.mapIso iy ≪≫ k ≪≫ ix.symm
  have hcomp : w₀.hom ≫ ix.hom = R.map iy.hom ≫ k.hom := by simp [w₀]
  let F := out(Z,A,hX,hB)
  let G₀ := out(W,A,hX,hB)
  let η : R.op ⋙ F ⟶ G₀ := (PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj).map j.hom.val
  refine ⟨w₀, ?_⟩
  change η.app (op y.1) (F.map w₀.hom.op (v C₁ D t).2) = (w C₂ D t).2
  have hf : F.map w₀.hom.op (F.map ix.hom.op x'.2) =
      F.map (R.map iy.hom).op (F.map k.hom.op x'.2) := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, hcomp, op_comp,
      F.map_comp, ConcreteCategory.comp_apply]
  rw [ex,ey]
  change η.app (op y.1) (F.map w₀.hom.op (F.map ix.hom.op x'.2)) = G₀.map iy.hom.op y'.2
  rw [hf]
  exact (NatTrans.naturality_apply η iy.hom.op (F.map k.hom.op x'.2)).trans (congrArg (G₀.map iy.hom.op) hk)


set_option backward.isDefEq.respectTransparency false in
theorem markedChartPairValue (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (v : values(Z,p,A,hX,hB)) (w : values(W,p,A,hX,hB))
    (hv : MarkedChartSections hX hB p A Z M v) (hw : MarkedChartSections hX hB p A W N w) 
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  ∀ [hL : L.IsEquivalence] [(R.sheafPushforwardContinuous (Type 1) J(W) J(Z)).IsEquivalence],
  let U₀ := SheafOfModules.toSheaf (ringCatSheaf ringF(Z)) ⋙ sheafCompose J(Z) (forget AddCommGrpCat.{1})
  ∀ (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (e : φ.geometric.L ≅ R.sheafPushforwardContinuous (Type 1) J(W) J(Z))
    (β : Sheaf.modulePullback ringF(Z) ringF(W) φ ≅ L),
    IsIso φ.structureMap →
    (∀ V z, φ.structureMap.hom.app V z =
      a.hom.app V ((e.hom.app ((sheafCompose J(Z) (forget CommRingCat.{1})).obj ringF(Z))).hom.app V z)) →
    (∀ (adj : Sheaf.modulePullback ringF(Z) ringF(W) φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction ringF(Z) ringF(W) φ → ∀ M,
      HEq (U₀.map (adj.homEquiv M (L.obj M)
        (β.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (L.obj M))
        (φ.geometric.adj.homEquiv (U₀.obj M) _ (e.hom.app (U₀.obj M)))) →
    (letI := derived_monoidal_structure ringF(Z)
     letI := derived_monoidal_structure ringF(W)
     letI := derived_symmetric_monoidal_tensor ringF(Z)
     letI := derived_symmetric_monoidal_tensor ringF(W)
     letI := derivedSheafMonoidalClosedData ringF(Z)
     letI := derivedSheafMonoidalClosedData ringF(W)
     let P := Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ
     letI : P.Braided := Sheaf.pullback_symmetric_monoidal ringF(Z) ringF(W) φ
     ∀ X, IsIso (monoidalInternalDualComparison P X)) →
  ∃ i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX),
    let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
    let T := (dx(W,hX)).obj (op cot(A,hX,hB))
    let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
        (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
    ∀ (D : Scheme.{0}) (t : D ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op m.conormal)).X.left),
      let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
      let x := v c D t
      let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
      let y := w c' D t
      ∃ k : R.obj y.1 ≅ x.1,
        j.hom.val.app (op y.1) ((out(Z,A,hX,hB)).map k.hom.op x.2) = y.2 := by
  intro u L hL hs U₀ φ e β hφ he hβ hd
  let r := W.e.trans Z.e.symm
  let hg := markedEquivalenceEtale (A := (sl(W)).X) (B := (sl(Z)).X) r
  let l₀ : r.hom ≫ Z.e.hom ≅ W.e.hom :=
    (α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
      (ρ_ W.e.hom)
  let sq := (markedChartSquareEvaluation Z W Z.hM.1 W.hM.1 r hg R b φ e a he hb).choose
  obtain ⟨c,hc⟩ := markedDerivedSquare hX.1 Z W (W.e.hom ≫ Z.e.inv) l₀ φ sq
  obtain ⟨δ,i,hD,hE,hδ,hi⟩ := markedDualOnSitesNormalized Z.F W.F Z.hF W.hF Z.hStk W.hStk
    Z.site W.site Z.hM.1 W.hM.1 topos(Z) topos(W) φ L β
    (dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1)
    (dmStackDerivedPullback W.e.hom hX.1 W.hM.1) hd c
  refine ⟨i, ?_⟩
  exact markedChartNormalizedValue hX hB p A Z W M N v w hv hw R post dense b a hb
    φ e β hφ he hβ c (hc _) δ i hD hE hδ (hi _)


set_option backward.isDefEq.respectTransparency false in
theorem markedChartPair (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (v : values(Z,p,A,hX,hB)) (w : values(W,p,A,hX,hB))
    (hv : MarkedChartSections hX hB p A Z M v) (hw : MarkedChartSections hX hB p A W N w) 
    (R : C(W) ⥤ C(Z)) [R.IsEquivalence] [R.IsContinuous J(W) J(Z)]
    [R.IsCocontinuous J(W) J(Z)]
    (post : ∀ x, (Over.post (X := x) R).IsEquivalence)
    (dense : ∀ x, (Over.post (X := x) R).IsDenseSubsite (J(W).over x) (J(Z).over (R.obj x)))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ ringF(Z).obj ≅ ringF(W).obj)
    (hb : ∀ y, ∃ h : ringF(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          ringF(W).obj.obj (op (u(W).obj y)),
        ringF(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  ∀ [L.IsEquivalence],
  ∃ i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX),
    let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
    let T := (dx(W,hX)).obj (op cot(A,hX,hB))
    let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
      (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
        (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
    ∀ (D : Scheme.{0}) (t : D ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op m.conormal)).X.left),
      let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
      let x := v c D t
      let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
      let y := w c' D t
      ∃ k : R.obj y.1 ≅ x.1,
        j.hom.val.app (op y.1) ((out(Z,A,hX,hB)).map k.hom.op x.2) = y.2 := by
  intro u L hL
  let r := W.e.hom ≫ Z.e.inv
  let k : W.e.inv ≫ r ≅ Z.e.inv :=
    (α_ W.e.inv W.e.hom Z.e.inv).symm ≪≫
      Bicategory.whiskerRightIso W.e.counit Z.e.inv ≪≫ (λ_ Z.e.inv)
  let η : pt(W) ⋙ R ≅ pt(Z) :=
    CategoryTheory.Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map W.e.inv) b ≪≫
      CategoryTheory.Functor.isoWhiskerRight
        ((Pseudofunctor.CoGrothendieck.mapCompIso W.e.inv r).symm ≪≫ coGrothendieckMapIso k) u(Z)
  have hs := markedSiteSheaves Z W R η
  obtain ⟨φ,e,β,hφ,he,hβ,hd⟩ := markedRingedReindex ringF(Z) ringF(W) R a hL
  exact markedChartPairValue hX hB p A Z W M N v w hv hw R post dense b a hb φ e β hφ he hβ hd

set_option backward.isDefEq.respectTransparency false in
theorem markedChartReverse (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (v : values(Z,p,A,hX,hB)) (w : values(W,p,A,hX,hB))
    (R : C(W) ⥤ C(Z)) (i : pt(W) ⋙ R ≅ pt(Z)) [(pt(W)).EssSurj]
    (β : R.op ⋙ out(Z,A,hX,hB) ≅ out(W,A,hX,hB))
    (hq :
    ∀ (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom),
      Bicategory.whiskerRightIso α p.left ≪≫ ((α_ l' W.e.hom p.left) ≪≫ d'.symm) =
        (α_ l Z.e.hom p.left) ≪≫ d.symm →
    ∀ (D : Scheme.{0}) (t : D ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op m.conormal)).X.left),
      let c : chartOf(Z,p) := ⟨U,l,e,P,g,s,m,o,d⟩
      let x := v c D t
      let c' : chartOf(W,p) := ⟨U,l',e',P,g,s,m,o,d'⟩
      let y := w c' D t
      ∃ k : R.obj y.1 ≅ x.1,
        β.hom.app (op y.1) ((out(Z,A,hX,hB)).map k.hom.op x.2) = y.2) :
    let η : (pt(Z)).op ⋙ out(Z,A,hX,hB) ≅ (pt(W)).op ⋙ out(W,A,hX,hB) :=
      Functor.isoWhiskerRight (NatIso.op i) _ ≪≫ Functor.isoWhiskerLeft (pt(W)).op β
    carries(W,Z,p,w,v,η.inv,A,hX,hB) := by
  intro η
  · let r := W.e.trans Z.e.symm
    let f : W.e.hom ≅ r.hom ≫ Z.e.hom :=
      ((α_ W.e.hom Z.e.inv Z.e.hom) ≪≫ Bicategory.whiskerLeftIso W.e.hom Z.e.counit ≪≫
        (ρ_ W.e.hom)).symm
    refine ⟨r,Bicategory.whiskerRightIso f p.left ≪≫ (α_ r.hom Z.e.hom p.left),?_⟩
    intro c l g d
    let := c.isClosedImmersion
    intro D z
    let α := Bicategory.whiskerLeftIso l f ≪≫ (α_ l r.hom Z.e.hom).symm
    have h' := markedChartCellReverse W.e.hom Z.e.hom r.hom f p.left l (ofPresheafHom (yoneda.map c.i)) c.toTarget c.overTarget
    obtain ⟨k,hk⟩ := hq c.U c.P d.toSource l d.etale c.etale c.toTarget c.smooth c.i
      d.overTarget c.overTarget α.symm h' D z
    obtain ⟨x,u,s,_,hx⟩ := markedChartPairOrbit (pt(Z)) (pt(W)) R i β (v d D z).2 (w c D z).2 k hk
    exact ⟨x,s,u,hx⟩

set_option backward.isDefEq.respectTransparency false in
theorem markedChartSectionsCompare (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (M : chartsOf(Z,p)) (N : chartsOf(W,p))
    (v : values(Z,p,A,hX,hB)) (w : values(W,p,A,hX,hB))
    (hv : MarkedChartSections hX hB p A Z M v) (hw : MarkedChartSections hX hB p A W N w) :
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX),
        let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
        let T := (dx(W,hX)).obj (op cot(A,hX,hB))
        let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
          (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
            (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
        let V := SheafOfModules.forget.{1} (ringCatSheaf ringF(W)) ⋙
          PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj
        let a : (pt(Z)).op ⋙ ((hOne(Z)).obj Y).val.presheaf ≅
            (pt(W)).op ⋙ ((hOne(W)).obj T).val.presheaf :=
          t _ ≪≫ CategoryTheory.Functor.isoWhiskerLeft (pt(W)).op (V.mapIso j)
        carries(Z,W,p,v,w,a.hom,A,hX,hB) ∧ carries(W,Z,p,w,v,a.inv,A,hX,hB) := by
  obtain ⟨R,b,i,a,hb,ha,hR,hc,hcc,post,dense⟩ := markedSiteNormalized Z W
  let u : ringCatSheaf ringF(W) ⟶ (R.sheafPushforwardContinuous RingCat.{1} J(W) J(Z)).obj
      (ringCatSheaf ringF(Z)) := ⟨CategoryTheory.Functor.whiskerRight a.inv
        (forget₂ CommRingCat RingCat.{1})⟩
  let L := SheafOfModules.pushforward.{1} u
  let t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf :=
    fun M => CategoryTheory.Functor.isoWhiskerRight (NatIso.op i) M.val.presheaf
  obtain ⟨hL,nat,lin⟩ := markedSiteModules Z W R i a ha
  have : L.IsEquivalence := hL
  obtain ⟨q,hq⟩ := markedChartPair hX hB p A Z W M N v w hv hw R post dense b a hb
  refine ⟨L,hL,inferInstance,t,nat,lin,q,?_⟩
  intro Y T j V η
  have : (Pseudofunctor.CoGrothendieck.map W.e.inv).IsEquivalence :=
    coGrothendieckMap_isEquivalence W.e.inv (fun x => by
      rw [← W.e.appEquivalence_inverse x]
      infer_instance)
  have : (pt(W)).IsEquivalence := pointsToBigFlat_isEquivalence W.F (X := X.X) W.e.inv
    (by infer_instance)
  let β : R.op ⋙ out(Z,A,hX,hB) ≅ out(W,A,hX,hB) := V.mapIso j
  constructor
  · let r := Z.e.trans W.e.symm
    let f : Z.e.hom ≅ r.hom ≫ W.e.hom :=
      ((α_ Z.e.hom W.e.inv W.e.hom) ≪≫ Bicategory.whiskerLeftIso Z.e.hom W.e.counit ≪≫
        (ρ_ Z.e.hom)).symm
    refine ⟨r,Bicategory.whiskerRightIso f p.left ≪≫ (α_ r.hom W.e.hom p.left),?_⟩
    intro c l g d
    let := c.isClosedImmersion
    intro D z
    let α := Bicategory.whiskerLeftIso l f ≪≫ (α_ l r.hom W.e.hom).symm
    have h := markedChartCell Z.e.hom W.e.hom r.hom f p.left l (ofPresheafHom (yoneda.map c.i)) c.toTarget c.overTarget
    obtain ⟨k,hk⟩ := hq c.U c.P l d.toSource c.etale d.etale c.toTarget c.smooth c.i
      c.overTarget d.overTarget α h D z
    obtain ⟨x,u,s,hx,_⟩ := markedChartPairOrbit (pt(Z)) (pt(W)) R i β (v c D z).2 (w d D z).2 k hk
    exact ⟨x,u,s,hx⟩
  · exact markedChartReverse hX hB p A Z W v w R i β hq


set_option backward.isDefEq.respectTransparency false in
theorem markedChartImageComparison (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (R S)
    (hR : IsMarkedChartImage hX hB p A Z R) (hS : IsMarkedChartImage hX hB p A W S) :
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX),
        ∀ x m, R x m ↔ S x (sec(Z,W,L,t,((dx(Z,hX)).obj (op cot(A,hX,hB))),(i.app (op cot(A,hX,hB))),x,m)) := by
  obtain ⟨M,I,v,hv,H⟩ := markedChartSectionsExist hX hB p A Z R hR
  obtain ⟨N,J,w,hw,K⟩ := markedChartSectionsExist hX hB p A W S hS
  obtain ⟨L,he,ha,t,nat,lin,i,f,g⟩ := markedChartSectionsCompare hX hB p A Z W M N v w hv hw
  refine ⟨L,he,ha,t,nat,lin,i,?_⟩
  let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
  let T := (dx(W,hX)).obj (op cot(A,hX,hB))
  let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
    (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
      (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
  let V := SheafOfModules.forget.{1} (ringCatSheaf ringF(W)) ⋙
    PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj
  let a : (pt(Z)).op ⋙ ((hOne(Z)).obj Y).val.presheaf ≅
      (pt(W)).op ⋙ ((hOne(W)).obj T).val.presheaf :=
    t _ ≪≫ CategoryTheory.Functor.isoWhiskerLeft (pt(W)).op (V.mapIso j)
  have forward := markedChartSectionsMap hX hB p A Z W M N I J v w a.hom f R S H K
  have back := markedChartSectionsMap hX hB p A W Z N M J I w v a.inv g S R K H
  intro x m
  refine ⟨forward x m, fun h => ?_⟩
  have hm : a.inv.app (op x) (a.hom.app (op x) m) = m :=
    ConcreteCategory.congr_hom (a.hom_inv_id_app (op x)) m
  exact hm ▸ back x (a.hom.app (op x) m) h

end HodgeAtoms.Stack
