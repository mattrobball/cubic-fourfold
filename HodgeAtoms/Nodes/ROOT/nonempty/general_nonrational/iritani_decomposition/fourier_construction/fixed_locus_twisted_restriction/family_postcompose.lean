module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_test
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open Pseudofunctor (CoGrothendieck)
open CategoryTheory.Functor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Transport the central family of an ordered comparison through a cell,
preserving its base, its map to the target and all marked points. -/
theorem bigJFixed_family_postcompose {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {k m : ℕ} {δ : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β : IntegralSingularHomology 2 (ComplexPoint F.over)} (σ : Fin k → Fin m)
    {Q : StackInGroupoids.{0}}
    (x : StackInGroupoids.Hom Q (stableMapDMRealization Y k δ).X)
    (y₀ y : StackInGroupoids.Hom Q (stableMapDMRealization F m β).X)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := (stableMapDMRealization F m β).X.toSchPseudofunctor)) y₀ y) :
    let L := CoGrothendieck.map x
    let R := CoGrothendieck.map y
    let R₀ := CoGrothendieck.map y₀
    (∃ u : L ⋙ stableMapCurve Y k δ ≅ R₀ ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R₀.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R₀.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (σ l) (R₀.obj z)).1) →
    ∃ u : L ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (σ l) (R.obj z)).1 := by
  intro L R R₀ h
  obtain ⟨v,hb,ht,hm⟩ := h
  let b : R₀ ≅ R := coGrothendieckMapIso c
  let g (z) : R₀.obj z ⟶ R.obj z := b.hom.app z
  have hg (z) : (g z).base = 𝟙 z.base := by
    change ((coGrothendieckMapIso c).hom.app z).base = _
    rw [coGrothendieckMapIso_hom_app]
    rfl
  let C := stableMapCurve F m β
  let w : L ⋙ stableMapCurve Y k δ ≅ R ⋙ C := v ≪≫ isoWhiskerRight b C
  have hw (z) : w.hom.app z = v.hom.app z ≫ C.map (g z) := rfl
  refine ⟨w,?_,?_,?_⟩
  · intro z
    have e := (stableMapCurve_isPullback (Y := F) (n  := m) (β := β) (z := R₀.obj z)
      (w := R.obj z) (g z)).w
    rw [hg] at e
    rw [hw,Category.assoc]
    exact (congrArg (fun a => v.hom.app z ≫ a) (e.trans (Category.comp_id _))).trans (hb z)
  · intro z
    have e := (markedMapCurveMap_cartesian ((stableMapFamily F m β).map (g z))).2.2
    rw [hw,Category.assoc]
    rw [← Category.assoc _ _ i.left, ← Category.assoc _ _ i.left]
    erw [e]
    exact ht z
  · intro z l
    have e := stableMapCurveMark_natural (Y := F) (n  := m) (β := β) (σ l)
      (z := R₀.obj z) (w := R.obj z) (g z)
    rw [hg] at e
    rw [hw,← Category.assoc,hm]
    exact e.trans (Category.id_comp _)

end HodgeAtoms.Stack
