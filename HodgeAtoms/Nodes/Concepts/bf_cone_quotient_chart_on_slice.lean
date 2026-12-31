module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.IsConePresentationChart
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u₁ u₂

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On a fixed slice model, mark both the graded image of the obstruction arrow
and its quotient chart on the given bundle after transport along the base equivalence. -/
@[blueprint "bf_cone_quotient_chart_on_slice"]
def BfConeQuotientChartOnSlice {S : Scheme.{0}} {X B : StackOver S}
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)}
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site)))]
    [HasDerivedCategory.{1} (Sheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X)
    (hM : IsSeparatedDMFiniteType (StackOver.ofSlice F hF hStk))
    (g : StackInGroupoids.Hom X.X (StackOver.ofSlice F hF hStk).X)
    (overBase : (g ≫ (StackOver.ofSlice F hF hStk).toBase :
      X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    (f : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X)
    (a : SmoothAtlas B.X.toSchPseudofunctor) (A : RelativeDmCotangentPresentation f)
    (K : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))))
    (φ : K ⟶ A.cotangentObject hM.1 hB)
    (P : GlobalTwoTermPresentation (StackOver.ofSlice F hF hStk).X hM.1 K)
    {W : StackInGroupoids.{0}} (C : PresentationCompatibleClosedSubconeStack X W)
    {r : ℕ} {N : StackFiniteLocallyFreeModule X.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r N)
    (q : StackInGroupoids.Hom V.total W) : Prop :=
  RealizesObstructionTheoryConeEmbedding.{u₁, u₂} hB F hF hStk site f hM.1 a A K φ
    (fun Ecal image model =>
      HasGradedConeChartIdentification (X := X) (M := StackOver.ofSlice F hF hStk)
        g overBase C image V.proj q
        (IsConePresentationChart (S := S) (F := F) (hF := hF) (hStk := hStk)
          site hM (bigFlatToSmallEtaleRingedTopos F hF hStk site hM.1)
          K Ecal image model P (Y := X.X) (hY := hX) g (r := r) (module := N) V))

end HodgeAtoms.Stack
