module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_shrink_dual
public section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open Ideal.extendedReesAlgebra AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A conormal frame restricts to the open chart with the transported
conormal sections and the restrictions along the chart point map. -/
theorem coneSpecialization_frameShrink
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (c : RelativeConeEmbeddingChart p.left) [IsAffine c.U] [IsAffine c.P] (n : ℕ)
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → W.M₁.carrier.val.obj (op c.point))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
    (c' : RelativeConeEmbeddingChart p.left) [IsAffine c'.U] [IsAffine c'.P]
    (sq : EmbeddingChartMorphism (g := 𝟙 X.X.toSchPseudofunctor) (i := 𝟙 B.X.toSchPseudofunctor)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := X.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left).symm) c c')
    [IsOpenImmersion sq.h] [IsOpenImmersion sq.r]
    (_pb : IsPullback c'.i sq.h sq.r c.i) :
    IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c'
      (fun k => sq.conormalSection (w k)) (fun k => W.M₁.carrier.val.map sq.pointMap.op (s k)) := by
  let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero ι
  refine (IsConormalFrame.parts hX.1 hB.1 E.presentation P.differential
    (P.iso.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s hw).elim fun y hy => ?_
  exact isConormalFrame_of_parts hX.1 hB.1 E.presentation P.differential
    (P.iso.hom ≫ E.morphism) W.M₁ W.dualIso₁ c' _ _ ⟨_,
    coneSpecialization_frameShrinkValues hX.1 hB.1 E.presentation P E.morphism sq w y hy.1,
    coneSpecialization_frameShrinkDual hX.1 P W.M₁ W.dualIso₁ sq s y hy.2⟩

end HodgeAtoms.Stack
