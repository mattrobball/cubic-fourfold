module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

universe u₁ u₂

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- For a morphism `p : X → S` over a base scheme `Base` (with `X` a Deligne–Mumford stack
presented by an fppf stack `F` and `S` an algebraic stack with smooth atlas `a`), a relative
cotangent presentation `A` of `p` defining `L := L_{X/S}`, and a morphism `φ : E → L` in the
small étale derived category, asserts that:
1. There exists an intrinsic relative normal cone package `C_{X/S} ↪ N` over `h¹/h⁰(L^∨)`
   realizing `realizesIntrinsicConeDescent` for an equivariant cotangent normal-sheaf chart
   model `chartModel` (built over `a`) and its local normal-cone inclusions, with an equivalence
   `modelN : N ≃ h¹/h⁰(L^∨)` over `X` whose functor is the ambient comparison.
2. The complex representing `L^∨` and its identification with `L^∨` are the chosen ones, so that no
   automorphism of `L^∨` enters. On every relative embedding chart `U ↪ P`, the chart equivalence
   `[N_{U/P}/T_{P/S}|_U] ≃ N ×_X U` composed with `modelN` agrees with the canonical derived-dual
   conormal-to-cotangent comparison
   `normalChartPicardRoof` for this same `L` and the point model `conormalQuotientPointModel`.
3. There exists an algebraic vector-bundle-stack model `Ecal` for `h¹/h⁰(E^∨)` such that the
   derived-dual Picard map of `φ` realizes a morphism `N → Ecal` over `X` whose restriction to
   `C_{X/S}` is an equivariant closed immersion onto a presentation-compatible closed subcone
   of `Ecal`, identifying the scalar action on `Ecal` with that of the good two-term truncation
   of `E^∨`.
4. The optional condition `extra` holds for this same target model, closed subcone, and
   equivalence to the derived-dual Picard stack. The optional `witnessCondition` can further
   constrain the cone package, action, chart model, local inclusions and ambient equivalence
   together with this target data. -/
@[blueprint "realizes_obstruction_theory_cone_embedding"]
def RealizesObstructionTheoryConeEmbedding {Base : Scheme.{0}}
    {S : StackInGroupoids.{0}}
    (hS : IsAlgebraicStack S)
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (φ : E ⟶ A.cotangentObject hX hS)
    (extra : (Ecal : StackInGroupoids.{0}) →
      PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal →
      (Ecal.toSchPseudofunctor.CoGrothendieck ≌
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck) →
      Prop := fun _ _ _ => True)
    (witnessCondition : Option (
      let X := StackOver.ofSlice F hF hStk
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      let N := (dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)).CoGrothendieck
      let T := (dmStackDualPicard F hF hStk site hX v E).CoGrothendieck
      (cone : RelativeClosedImmersionPackage X.X N) →
      Cones.PointedContractingA1Action X.X cone.cone cone.coneProjection X.toBase →
      (chartModel : CotangentNormalSheafCharts p X.toBase) →
      RelativeConeLocalInclusions chartModel →
      (cone.ambient.toSchPseudofunctor.CoGrothendieck ≌ N) →
      (Ecal : StackInGroupoids.{0}) →
      PresentationCompatibleClosedSubconeStack X Ecal →
      (Ecal.toSchPseudofunctor.CoGrothendieck ≌ T) → Prop) := none) : Prop :=
  let X := StackOver.ofSlice F hF hStk
  let O := FlatRing(site)
  let J := FlatTopology(F, site)
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let L := A.cotangentObject hX hS
  let ambPic := dmStackDualPicard F hF hStk site hX v L
  let Fl := SheafOfModules.{1} (ringCatSheaf O)
  let dual := DmStackDualComplex F hF hStk site hX v
    (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))
  let KL := dual.obj (op L)
  let KE := dual.obj (op E)
  let forgetAb := SheafOfModules.toSheaf (ringCatSheaf O)
  let abDerived := forgetAb.mapDerivedCategory.obj KL
  let Qab := DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{1})
  let H := derivedPicardDiagram J
  let T : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ ⥤
      Arrow (Sheaf J AddCommGrpCat.{1}) :=
    transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1}) inferInstance
  let h : ∀ K, (H K).Transition := fun K => by
    change (PicardStackDiagram.ofArrow J _).Transition
    exact quotientPicardRestriction J _
  let tgtPic := dmStackDualPicard F hF hStk site hX v E
  ∃ (Krep : CochainComplex Fl ℤ)
    (eK : (DerivedCategory.Q (C := Fl)).obj Krep ≅ KL)
    (KrepE : CochainComplex Fl ℤ)
    (eKE : (DerivedCategory.Q (C := Fl)).obj KrepE ≅ KE),
    let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let representativePic := picardStackOfComplex J additiveK
    let representativeIso : Qab.obj additiveK ≅ Qab.obj (Qab.objPreimage abDerived) :=
      (forgetAb.mapDerivedCategoryFactors.symm.app Krep) ≪≫
        forgetAb.mapDerivedCategory.mapIso eK ≪≫
        (Qab.objObjPreimageIso abDerived).symm
    ∃ (maps : PicardStackDiagram.LocalizedMaps H h Qab.obj)
      (chain : ∀ {K L}, (K ⟶ L) →
        (H K).Hom (H L) (h K) (h L)),
      (∃ hRep : Krep = (DerivedCategory.Q (C := Fl)).objPreimage KL,
        eK = eqToIso (congrArg (DerivedCategory.Q (C := Fl)).obj hRep) ≪≫
          (DerivedCategory.Q (C := Fl)).objObjPreimageIso KL) ∧
      IsDerivedPicardAssignment J T Qab H h (@maps) (@chain) ∧
      ∃ (representativeMap : representativePic ⟶ ambPic)
        (coneWithAction : Σ cone : RelativeClosedImmersionPackage X.X ambPic.CoGrothendieck,
          Cones.PointedContractingA1Action X.X cone.cone cone.coneProjection X.toBase)
        (localData : Σ chartModel : CotangentNormalSheafCharts p X.toBase,
          RelativeConeLocalInclusions chartModel)
        (ambientEq : coneWithAction.1.ambient = localData.1.normal)
        (modelN : coneWithAction.1.ambient.toSchPseudofunctor.CoGrothendieck ≌ ambPic.CoGrothendieck)
        (Ecal : StackInGroupoids.{0})
        (image : PresentationCompatibleClosedSubconeStack X Ecal)
        (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ tgtPic.CoGrothendieck)
        (picardMap : ambPic ⟶ tgtPic)
        (dualMap : StackInGroupoids.Hom coneWithAction.1.ambient Ecal)
        (e : Bicategory.Equivalence coneWithAction.1.cone.toSchPseudofunctor
          image.subcone.toStack.toSchPseudofunctor),
        let coneData := coneWithAction.1
        let coneAction := coneWithAction.2
        let chartModel := localData.1
        let localInclusions := localData.2
        let ambient : StackOver Base := ⟨Ecal, image.p.vcomp X.toBase⟩
        let incl := (ClosedSubstack.inclusionOver ambient image.subcone).left
        HEq representativeMap (maps representativeIso.hom).toStrongTrans ∧
        chartModel.targetAtlas = a ∧
        (ambientEq ▸ coneData.ambientProjection : StackInGroupoids.Hom chartModel.normal X.X) =
          chartModel.projection ∧
        modelN.functor = coneData.ambientComparison ∧
        Nonempty (modelN.functor ⋙ Pseudofunctor.CoGrothendieck.forget ambPic ⋙ AsSmall.down ≅
          Pseudofunctor.CoGrothendieck.map coneData.ambientProjection ⋙
            sliceExtensionTotalComparison F) ∧
        IsAlgebraicStack chartModel.normal ∧
        IsAlgebraicStack Ecal ∧
        realizesIntrinsicConeDescent.{u₁, u₂} chartModel localInclusions coneData.coneProjection
          (ambientEq ▸ coneData.inclusion) coneAction ∧
        (∀ chart : RelativeConeEmbeddingChart p,
          RealizesConeChartPicardComparison hS F hF hStk site p hX a A chartModel chart Krep
            representativeMap
            (ambientEq ▸ coneData.ambientComparison :
              chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤ ambPic.CoGrothendieck)) ∧
        Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget tgtPic ⋙ AsSmall.down ≅
          Pseudofunctor.CoGrothendieck.map image.p ⋙ sliceExtensionTotalComparison F) ∧
        IsDerivedDualPicardMap F hF hStk site hX v E L φ picardMap ∧
        Nonempty (coneData.ambientComparison ⋙ Pseudofunctor.CoGrothendieck.map picardMap ≅
          Pseudofunctor.CoGrothendieck.map dualMap ⋙ model.functor) ∧
        (∃ embedding : Cones.EquivariantMorphism coneAction image.contractionAction,
          embedding.φ = Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) ∧
        Stack.IsClosedImmersion (X := coneData.cone) (Y := Ecal)
          (Pseudofunctor.StrongTrans.vcomp coneData.inclusion dualMap) ∧
        Nonempty (dualMap ≫ image.p ≅ coneData.ambientProjection) ∧
        Nonempty (e.hom ≫ incl ≅ coneData.inclusion ≫ dualMap) ∧
        Nonempty ((e.hom ≫ incl) ≫ image.p ≅ coneData.coneProjection) ∧
        let trunc := (goodTruncationArrow Fl).obj KrepE
        ComparesDerivedPicardScalarAction F hF hStk site trunc
          (V := Ecal) (π := image.p) image.contractionAction tgtPic
          (dmStackDualPicardZero F hF hStk site hX v E) model ∧
        match witnessCondition with
        | none => extra Ecal image model
        | some condition =>
          condition coneData coneAction chartModel localInclusions modelN Ecal image model ∧
          extra Ecal image model

end HodgeAtoms