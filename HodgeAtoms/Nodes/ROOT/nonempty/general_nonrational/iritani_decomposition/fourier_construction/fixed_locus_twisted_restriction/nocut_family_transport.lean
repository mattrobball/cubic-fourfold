module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_comparison

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open Pseudofunctor (CoGrothendieck)
open CategoryTheory.Functor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false
/-- Cancel a reindexing isomorphic to the identity in a comparison of stable
map families, retaining the base, target and marking equations. -/
theorem bigJFixed_nocut_family_transport {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {k m : ℕ} {δ : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β : IntegralSingularHomology 2 (ComplexPoint F.over)} (σ : Fin k ≃ Fin m)
    (τ : StackInGroupoids.Hom (stableMapDMRealization F m β).X (stableMapDMRealization Y k δ).X)
    (r : StackInGroupoids.Hom (stableMapDMRealization F m β).X (stableMapDMRealization F m β).X)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization F m β).X.toSchPseudofunctor)
      (G := (stableMapDMRealization F m β).X.toSchPseudofunctor))
      r (𝟙 (stableMapDMRealization F m β).X.toSchPseudofunctor)) :
    let L := CoGrothendieck.map τ
    let R := CoGrothendieck.map r
    (∃ u : L ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (σ l) (R.obj z)).1) →
    BigJFixedCurveComparison σ i.left τ (stableMapCurve Y k δ) (stableMapCurve F m β)
    (fun z => stableMapCurveBase z) (fun z => stableMapCurveBase z)
    (fun z l => (stableMapCurveMark l z).1) (fun z l => (stableMapCurveMark l z).1)
    (fun z => ((stableMapFamily Y k δ).obj z).fiber.of.obj.map ≫ pullback.fst _ _)
    (fun z => pullback F.structureMap ((stableMapFamily F m β).obj z).base.hom)
    (fun z => ((stableMapFamily F m β).obj z).fiber.of.obj.map)
    (fun _ => pullback.fst _ _) := by
  intro L R h
  exact bigJFixed_vertical_comparison σ i.left τ r (stableMapCurve Y k δ) (stableMapCurve F m β)
    (fun z => stableMapCurveBase z) (fun z => stableMapCurveBase z)
    (fun z l => (stableMapCurveMark l z).1) (fun z l => (stableMapCurveMark l z).1)
    (fun z => ((stableMapFamily Y k δ).obj z).fiber.of.obj.map ≫ pullback.fst _ _)
    (fun z => pullback F.structureMap ((stableMapFamily F m β).obj z).base.hom)
    (fun z => ((stableMapFamily F m β).obj z).fiber.of.obj.map)
    (fun _ => pullback.fst _ _) h (bigJFixed_family_vertical (F := F) (m := m) (β := β) r c)
end HodgeAtoms.Stack
