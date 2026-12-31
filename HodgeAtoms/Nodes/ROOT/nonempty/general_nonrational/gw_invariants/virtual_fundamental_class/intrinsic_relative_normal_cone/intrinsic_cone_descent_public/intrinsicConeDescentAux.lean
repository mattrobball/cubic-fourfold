module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.comparesIntrinsicConeScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.hasLinearPicardEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public noncomputable section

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

universe u v

/-- The derived Picard diagram on the big flat topology. This is an abbreviation for the
canonical diagram, intended to be transparent so it matches the local definition in
`RealizesObstructionTheoryConeEmbedding`. -/
noncomputable abbrev coneChartH {Base : Scheme.{0}}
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
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})] :=
  derivedPicardDiagram (FlatTopology(F, site))

/-- The good-truncation arrow functor underlying the big-flat derived Picard diagram.
This is an abbreviation for the canonical transported arrow, intended to be transparent so it
matches the local definition in `RealizesObstructionTheoryConeEmbedding`. -/
noncomputable abbrev coneChartT {Base : Scheme.{0}}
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
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})] :=
  transportedGoodTruncationArrow
    (A := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) inferInstance

/-- The transition maps of the derived Picard diagram on the big flat topology. This is an
abbreviation intended to be transparent so it matches the local definition in
`RealizesObstructionTheoryConeEmbedding`. -/
noncomputable abbrev coneChartTransition {Base : Scheme.{0}}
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
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})] :
    ∀ K, ((derivedPicardDiagram (FlatTopology(F, site))) K).Transition := fun K => by
  change (PicardStackDiagram.ofArrow (FlatTopology(F, site)) _).Transition
  exact quotientPicardRestriction (FlatTopology(F, site)) _

/-- The isomorphism identifying the localized representative complex with the
abelian derived object underlying `KL`, written without local definitions in its type. This is
an abbreviation intended to be transparent so it matches the representative isomorphism in
`RealizesObstructionTheoryConeEmbedding`. -/
noncomputable abbrev coneChartRepresentativeIso {Base : Scheme.{0}}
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
    (KL : DerivedCategory.{1} Modules(FlatRing(site))) :
    (DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).obj
      (((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
          ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage KL)) ≅
    (DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).obj
      ((DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).objPreimage
        ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj KL)) :=
  let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
  let Krep := (DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage KL
  let eK := (DerivedCategory.Q (C := Modules(FlatRing(site)))).objObjPreimageIso KL
  let Qab := DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})
  let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
  let abDerived := (forgetAb.mapDerivedCategory).obj KL
  (forgetAb.mapDerivedCategoryFactors.symm.app Krep) ≪≫
    forgetAb.mapDerivedCategory.mapIso eK ≪≫
    (Qab.objObjPreimageIso abDerived).symm

/-- The data of the chartwise Picard comparison clause for a chart model, derived-dual
object `KL` and ambient comparison `n`.  It is a structure so callers project its fields
without unfolding a long existential type. -/
structure ConeChartPicardData {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (KL : DerivedCategory.{1} Modules(FlatRing(site)))
    (n : chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)).CoGrothendieck) : Type _ where
  G : PicardStackDiagram.LocalizedMaps
    (derivedPicardDiagram (FlatTopology(F, site))) (coneChartTransition F hF hStk site)
    (DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).obj
  chain : ∀ {K L}, (K ⟶ L) →
    ((derivedPicardDiagram (FlatTopology(F, site))) K).Hom
      ((derivedPicardDiagram (FlatTopology(F, site))) L)
      (coneChartTransition F hF hStk site K) (coneChartTransition F hF hStk site L)
  assignment : IsDerivedPicardAssignment (FlatTopology(F, site))
    (coneChartT F hF hStk site)
    (DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}))
    (derivedPicardDiagram (FlatTopology(F, site)))
    (coneChartTransition F hF hStk site) (@G) (@chain)
  representativeMap : picardStackOfComplex (FlatTopology(F, site))
    (((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage KL)) ⟶
    dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)
  heq : HEq representativeMap
    (G (coneChartRepresentativeIso F hF hStk site KL).hom).toStrongTrans
  charts : ∀ chart : RelativeConeEmbeddingChart p,
    RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage KL)
      representativeMap n

/-- The chartwise Picard comparison clause for a chart model, derived-dual object `KL`
and ambient comparison `n`, as a proposition. This is an abbreviation for `Nonempty` of the
data structure, intended to be transparent so callers can eliminate it. -/
abbrev ConeChartPicardClause {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (KL : DerivedCategory.{1} Modules(FlatRing(site)))
    (n : chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
      (dmStackDualPicard F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)).CoGrothendieck) : Prop :=
  Nonempty (ConeChartPicardData F hF hStk site S hS p hX a A chartModel KL n)

/-- The full data returned by `intrinsicConeDescent`, packaged as a structure so callers
project fields without unfolding a long existential and its local definitions. -/

theorem coneChartClauseTransport {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep : CochainComplex Modules(FlatRing(site)) ℤ)
    (KL : DerivedCategory.{1} Modules(FlatRing(site)))
    (eK : (DerivedCategory.Q (C := Modules(FlatRing(site)))).obj Krep ≅ KL) :
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
    let J := FlatTopology(F, site)
    let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    ∀ (Qab : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ ⥤
        DerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})) [Qab.EssSurj]
      (H : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ →
        PicardStackDiagram (AsSmall.{1} F.CoGrothendieck)ᵒᵖ)
      (T : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ ⥤ Arrow (Sheaf J AddCommGrpCat.{1}))
      (h : ∀ K, (H K).Transition)
      (representativeIso : Qab.obj additiveK ≅ Qab.obj (Qab.objPreimage
        (forgetAb.mapDerivedCategory.obj KL)))
      {n1 n2 : chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS)).CoGrothendieck}
      (hn : n1 = n2),
      (∃ (G : PicardStackDiagram.LocalizedMaps H h Qab.obj)
        (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
        IsDerivedPicardAssignment J T Qab H h (@G) (@chain) ∧
        ∃ representativeMap : picardStackOfComplex J additiveK ⟶
            dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
              (A.cotangentObject hX hS),
          HEq representativeMap (G representativeIso.hom).toStrongTrans ∧
          ∀ chart : RelativeConeEmbeddingChart p,
            RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart
              Krep representativeMap n1) →
      ∃ (G : PicardStackDiagram.LocalizedMaps H h Qab.obj)
        (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
        IsDerivedPicardAssignment J T Qab H h (@G) (@chain) ∧
        ∃ representativeMap : picardStackOfComplex J additiveK ⟶
            dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
              (A.cotangentObject hX hS),
          HEq representativeMap (G representativeIso.hom).toStrongTrans ∧
          ∀ chart : RelativeConeEmbeddingChart p,
            RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart
              Krep representativeMap n2 := by
  intro forgetAb J additiveK Qab instQab H T h representativeIso n1 n2 hn hchart
  refine hchart.elim fun G hG => hG.elim fun chain hch => hch.2.elim
    fun representativeMap hrep =>
    ⟨G, chain, hch.1, representativeMap, hrep.1, fun c => hn ▸ hrep.2 c⟩

end HodgeAtoms.Stack
