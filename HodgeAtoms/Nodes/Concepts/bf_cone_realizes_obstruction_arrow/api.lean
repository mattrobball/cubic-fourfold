module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u₁ u₂

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A marked quotient chart condition on one slice model of `X`, for the pulled-back
obstruction arrow, realizes the cone of the obstruction arrow. -/
theorem bfConeRealizesObstructionArrow_of_sliceModel {S : Scheme.{0}} {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX hB)
    {W : StackInGroupoids.{0}} (C : PresentationCompatibleClosedSubconeStack X W)
    {r : ℕ} {N : StackFiniteLocallyFreeModule X.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r N)
    (q : StackInGroupoids.Hom V.total W)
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
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.X.toSchPseudofunctor)
    (overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase)
    (hM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofSlice F hF hStk) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice F hF hStk))
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation (X := (StackOver.ofSlice F hF hStk).X) (S := B.X)
      (e.hom ≫ p.left))
    (P : GlobalTwoTermPresentation (StackOver.ofSlice F hF hStk).X hM.1
      ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution)))
    (h : BfConeQuotientChartOnSlice.{u₁, u₂} (X := X) (B := B) (F := F) (hF := hF)
      (hStk := hStk) site hX hB hM e.inv overBase (e.hom ≫ p.left) a A
      ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution))
      ((dmStackDerivedPullback e.hom hX hM.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX hM.1 hB hB p.left (e.hom ≫ p.left) e.hom
          (𝟙 B.X.toSchPseudofunctor)
          (Bicategory.rightUnitor (a := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
            (b := B.X.toSchPseudofunctor) (e.hom ≫ p.left)).symm
          E.presentation A).val)
      P C V q) :
    BfConeRealizesObstructionArrow.{u₁, u₂} hX hB p E C V q := by
  exact ⟨F, hF, hStk, site, e, overBase, hM, a, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, A, P, h⟩

/-- The defining unfolding of `BfConeRealizesObstructionArrow`: it holds exactly when there are a
slice model of `S` presenting `X`, an equivalence back over `S`, a smooth atlas of `B`, derived
category instances, a relative cotangent presentation and a two-term presentation of the pulled
back resolution such that the corresponding cone quotient chart is realized. -/
theorem bfConeRealizesObstructionArrow_iff {S : Scheme.{0}} {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX hB)
    {W : StackInGroupoids.{0}} (C : PresentationCompatibleClosedSubconeStack X W)
    {r : ℕ} {N : StackFiniteLocallyFreeModule X.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r N)
    (q : StackInGroupoids.Hom V.total W) :
    BfConeRealizesObstructionArrow.{u₁, u₂} hX hB p E C V q ↔
    ∃ (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
      (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
      (hStk : F.IsStack (Scheme.fppfTopology.over S))
      (site : @StackBigFlatSite S F (fun T => hF (op T))),
      let M := StackOver.ofSlice F hF hStk
      let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
      ∃ (e : Bicategory.Equivalence M.X.toSchPseudofunctor X.X.toSchPseudofunctor)
        (overBase : e.inv ≫ M.toBase ≅ X.toBase)
        (hM : IsDeligneMumford M.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack M ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack M)
        (a : SmoothAtlas B.X.toSchPseudofunctor)
        (_hComp : GrothendieckTopology.HasSheafCompose J (forget₂ CommRingCat.{1} RingCat.{1}))
        (_hSheaf : HasSheafify J AddCommGrpCat.{1})
        (_hLoc : GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{1}),
        letI := _hComp
        letI := _hSheaf
        letI := _hLoc
        ∃ (hFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
            (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))))
          (hAb : HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})),
          letI := hFl
          letI := hAb
          let f : StackInGroupoids.Hom M.X B.X := e.hom ≫ p.left
          let square : e.hom ≫ p.left ≅ f ≫ 𝟙 B.X.toSchPseudofunctor :=
            (Bicategory.rightUnitor (a := M.X.toSchPseudofunctor)
              (b := B.X.toSchPseudofunctor) f).symm
          let pull := dmStackDerivedPullback e.hom hX hM.1
          let K := pull.obj (DerivedCategory.Q.obj E.resolution)
          ∃ (A : RelativeDmCotangentPresentation f)
            (P : GlobalTwoTermPresentation M.X hM.1 K),
            let φ := pull.map E.morphism ≫
              (RelativeDmCotangentDescent hX hM.1 hB hB p.left f e.hom
                (𝟙 B.X.toSchPseudofunctor) square E.presentation A).val
            BfConeQuotientChartOnSlice.{u₁, u₂} (X := X) (B := B) (F := F) (hF := hF) (hStk := hStk)
              site hX hB hM e.inv overBase f a A K φ P C V q := by
  rfl

end HodgeAtoms.Stack
