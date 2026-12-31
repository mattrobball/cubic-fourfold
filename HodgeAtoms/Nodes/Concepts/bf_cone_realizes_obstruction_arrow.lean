module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u₁ u₂

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The specified graded closed subcone and the map of the actual bundle to its
ambient stack realize the dual of the given full obstruction morphism. A slice
presentation is related to the original stack by an equivalence over the base. -/
@[blueprint "bf_cone_realizes_obstruction_arrow"]
def BfConeRealizesObstructionArrow {S : Scheme.{0}} {X B : StackOver S}
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX hB)
    {W : StackInGroupoids.{0}} (C : PresentationCompatibleClosedSubconeStack X W)
    {r : ℕ} {N : StackFiniteLocallyFreeModule X.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r N)
    (q : StackInGroupoids.Hom V.total W) : Prop :=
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
            site hX hB hM e.inv overBase f a A K φ P C V q

end HodgeAtoms.Stack
