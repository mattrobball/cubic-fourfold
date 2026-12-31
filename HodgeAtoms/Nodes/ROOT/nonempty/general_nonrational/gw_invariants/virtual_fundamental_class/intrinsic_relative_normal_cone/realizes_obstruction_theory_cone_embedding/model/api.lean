module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding

/-!
# The target model of a realized cone embedding

The target model of a realized cone embedding, with which every additional condition on that
model can be added.
-/

public section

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
/-- A realized cone embedding has an algebraic target stack, a closed subcone and a model over the
base which satisfy the additional condition, and with which the cone embedding is realized for every
other condition they satisfy. -/
theorem RealizesObstructionTheoryConeEmbedding.exists_model {Base : Scheme.{0}}
    {S : StackInGroupoids.{0}}
    {hS : IsAlgebraicStack S}
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over Base)}
    {site : @StackBigFlatSite Base F (fun T => hF (op T))}
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    {p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S}
    {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}
    {a : SmoothAtlas S.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation p}
    {E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))}
    {φ : E ⟶ A.cotangentObject hX hS}
    {extra : (Ecal : StackInGroupoids.{0}) →
      PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal →
      (Ecal.toSchPseudofunctor.CoGrothendieck ≌
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck) → Prop}
    (R : RealizesObstructionTheoryConeEmbedding.{u₁, u₂} hS F hF hStk site p hX a A E φ extra) :
    ∃ (Ecal : StackInGroupoids.{0})
      (image : PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal)
      (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck),
      IsAlgebraicStack Ecal ∧
      Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map image.p ⋙ sliceExtensionTotalComparison F) ∧
      extra Ecal image model ∧
      ∀ extra' : (Ecal : StackInGroupoids.{0}) →
          PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal →
          (Ecal.toSchPseudofunctor.CoGrothendieck ≌
            (dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck) → Prop,
        extra' Ecal image model →
          RealizesObstructionTheoryConeEmbedding.{u₁, u₂} hS F hF hStk site p hX a A E φ
            extra' := by
  obtain ⟨Krep, eK, KrepE, eKE, maps, chain, hcan, hassign, representativeMap, coneWithAction,
    localData, ambientEq, modelN, Ecal, image, model, picardMap, dualMap, e, h₁, h₂, h₃, h₄, h₅, h₆, hE, h₈,
    h₉, hm, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, hextra⟩ := R
  refine ⟨Ecal, image, model, hE, hm, hextra, fun extra' hextra' => ?_⟩
  exact ⟨Krep, eK, KrepE, eKE, maps, chain, hcan, hassign, representativeMap, coneWithAction,
    localData, ambientEq, modelN, Ecal, image, model, picardMap, dualMap, e, h₁, h₂, h₃, h₄, h₅, h₆, hE, h₈,
    h₉, hm, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, hextra'⟩

end HodgeAtoms
