module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.linear_picard_site_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site


open Pseudofunctor.CoGrothendieck (map)
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Scalar and zero witnesses on one strict total model satisfying a specified
ambient condition. The condition will record compatibility on the charts. -/
public structure NormalSectionData {Base : Scheme.{0}}
    {X N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X (schemeStack Base)}
    {π : StackInGroupoids.Hom N X}
    (act : HodgeAtoms.Cones.PointedContractingA1Action X N π p)
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ Fbig.CoGrothendieck)
    (R : (N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck) → Prop) :
    Prop where
  witnesses :
    ∃ m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck,
      ∃ h : m.functor ⋙ map (totalStackProj P) = map π ⋙ E,
      let n := m.functor ⋙ totalStackComparison P
      ∃ (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj.obj
            (op (n.obj z).base.base))
        (c : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
          let y := n.obj z
          n.obj ⟨z.base, (act.m z.base r).obj z.fiber⟩ ≅
            ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
        (z0 : ∀ z : N.toSchPseudofunctor.CoGrothendieck,
          let y := n.obj z
          n.obj ⟨z.base, (act.zeroSection.app ⟨op z.base⟩).toFunctor.obj
            ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅
            ⟨y.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op y.base⟩) _
              (L.monoidal y.base).toMonoidalCategoryStruct⟩)
        (zero : map act.zeroSection ⋙ m.functor ≅ E ⋙ map (scalarZeroSection L)),
        (∀ z r, HEq (s z r).down r) ∧
        (∀ z, HEq (z0 z).hom ((totalStackComparison P).map
          (zero.hom.app ((map π).obj z) ≫
            (map (scalarZeroSection L)).map ((eqToIso h.symm).hom.app z)))) ∧
        normalGlobalScalarCoherence act L n s c z0 ∧
        normalGlobalScalarUnitMulCoherence act L n s c ∧ R m

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The strict module presentation and chart condition at an explicit complex. -/
public structure NormalModulePresentationAt {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep : CochainComplex Modules(FlatRing(site)) ℤ) : Prop where
  presentation :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let trunc := (goodTruncationArrow Modules(O)).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let M := (moduleQuotient_linearPicard O trunc.hom).choose
    let e := cotangentBigFlatSiteEquivalence F
    let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
    let P := e.functor.op.toPseudofunctor.comp Q
    let L := (linearPicard_siteEquivalence e
      (cotangentBigFlatSiteEquivalence_inducedTopology F site)
      ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ O
      (cotangentBigFlatSiteEquivalence_ringIso F site) Q M).choose
    let act := shared.action
    NormalSectionData act L E (fun m =>
        let n := m.functor ⋙ totalStackComparison P
        let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
        let Qrep := picardStackOfComplex J additiveK
        let Pflat := dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)
        let sq := (goodTruncationArrowMapIso W Krep).hom
        ∀ (g : (PicardStackDiagram.ofArrow J t).Hom
            (PicardStackDiagram.ofArrow J ((goodTruncationArrow _).obj additiveK))
            (quotientPicardRestriction J _) (quotientPicardRestriction J _))
          (g' : Q ⟶ Qrep) (d : Qrep ⟶ Pflat),
          IsAdditiveQuotientPushforward J sq g → HEq g' g.toStrongTrans →
          ∀ chart, RealizesConeChartPicardComparison hS F hF hStk site p hX a A shared chart
            Krep d (n ⋙ coGrothendieckPrecomp e.functor Q ⋙ map g' ⋙ map d))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A presentation of the chosen normal stack on the module quotient of the
good truncation. The test scalars, zero comparison and the ambient chart maps
all refer to the same equivalence. -/
public structure NormalModulePresentation {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase) : Prop where
  atRepresentative :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := FlatRing(site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let K := (DmStackDualComplex F hF hStk site hX v
      (HodgeAtoms.derivedSheafMonoidalClosedData O)).obj (op (A.cotangentObject hX hS))
    let Krep := (DerivedCategory.Q (C := Modules(O))).objPreimage K
    NormalModulePresentationAt F hF hStk site S hS p a hX A shared Krep

end HodgeAtoms.Stack
