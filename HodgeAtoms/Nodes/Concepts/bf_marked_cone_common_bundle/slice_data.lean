module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly
public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

structure MarkedConeSlice {S : Scheme.{0}} (X : StackOver S) where
  F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}
  hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)
  hStk : F.IsStack (Scheme.fppfTopology.over S)
  site : @StackBigFlatSite S F (fun T => hF (op T))
  e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    X.X.toSchPseudofunctor
  overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase
  hM : IsSeparatedDMFiniteType (StackOver.ofSlice F hF hStk)
  hFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
    (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site)))
  hAb : HasDerivedCategory.{1} (Sheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
    site.siteTopology) AddCommGrpCat.{1})

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)

variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  {hX : IsSeparatedDMFiniteType X} {hB : SmoothAlgebraicStackOfDimension B b}
  {p : StackOver.Hom X B} {E : RelativePerfectObstructionTheory p.left hX.1 hB.1}
  {r₁ r₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)

structure MarkedConeInput (Z : MarkedConeSlice X) where
  a : SmoothAtlas B.X.toSchPseudofunctor
  A : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ p.left)
  P : GlobalTwoTermPresentation (sl(Z)).X Z.hM.1
    ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).obj (DerivedCategory.Q.obj E.resolution))
  chart :
    letI := Z.hFl
    letI := Z.hAb
    BfConeQuotientChartOnSlice.{0, 0} (X := X) (B := B) (F := Z.F) (hF := Z.hF)
      (hStk := Z.hStk) Z.site hX.1 hB.1 Z.hM Z.e.inv Z.overBase (Z.e.hom ≫ p.left) a A
      ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).obj (DerivedCategory.Q.obj E.resolution))
      ((dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left (Z.e.hom ≫ p.left) Z.e.hom
          (𝟙 B.X.toSchPseudofunctor)
          (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
            (b := B.X.toSchPseudofunctor) (Z.e.hom ≫ p.left)).symm E.presentation A).val)
      P G.presentation.cone G.V₁ (G.bundleEq ▸ G.presentation.quotient).left

theorem markedConeSliceOfWitness : ∃ Z : MarkedConeSlice X, Nonempty (MarkedConeInput G Z) := by
  obtain ⟨F, hF, st, site, e, overBase, hM, a, hC, hSh, hW, hFl, hAb, A, P, h⟩ :=
    (bfConeRealizesObstructionArrow_iff.{0,0} hX.1 hB.1 p E G.presentation.cone G.V₁
      (G.bundleEq ▸ G.presentation.quotient).left).mp G.realizesMorphism
  exact ⟨⟨F, hF, st, site, e, overBase, hM, hFl, hAb⟩, ⟨⟨a, A, P, h⟩⟩⟩

end HodgeAtoms.Stack
