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

/-- A cell from the component map to the specified gluing transports the
isomorphism of pulled families, including its values and marked sections. -/
theorem bigJFixed_family_precompose {Y F : SmoothProjectiveComplexVariety} (i : F.over ⟶ Y.over)
    {k m : ℕ} {δ : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {β : IntegralSingularHomology 2 (ComplexPoint F.over)} (σ : Fin k → Fin m)
    {Q : StackInGroupoids.{0}}
    (x x' : StackInGroupoids.Hom Q (stableMapDMRealization Y k δ).X)
    (y : StackInGroupoids.Hom Q (stableMapDMRealization F m β).X)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Q.toSchPseudofunctor) (G := (stableMapDMRealization Y k δ).X.toSchPseudofunctor)) x' x) :
    let L := CoGrothendieck.map x
    let R := CoGrothendieck.map y
    let L' := CoGrothendieck.map x'
    (∃ u : L ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (σ l) (R.obj z)).1) →
    ∃ u : L' ⋙ stableMapCurve Y k δ ≅ R ⋙ stableMapCurve F m β,
      (∀ z, u.hom.app z ≫ stableMapCurveBase (R.obj z) = stableMapCurveBase (L'.obj z)) ∧
      (∀ z, u.hom.app z ≫ ((stableMapFamily F m β).obj (R.obj z)).fiber.of.obj.map ≫
        pullback.fst _ _ ≫ i.left =
        ((stableMapFamily Y k δ).obj (L'.obj z)).fiber.of.obj.map ≫ pullback.fst _ _) ∧
      ∀ z l, (stableMapCurveMark l (L'.obj z)).1 ≫ u.hom.app z =
        (stableMapCurveMark (σ l) (R.obj z)).1 := by
  intro L R L' h
  obtain ⟨u,hb,ht,hm⟩ := h
  let v : L' ≅ L := coGrothendieckMapIso c
  let f (z) : L'.obj z ⟶ L.obj z := v.hom.app z
  have hf (z) : (f z).base = 𝟙 z.base := by
    change ((coGrothendieckMapIso c).hom.app z).base = _
    rw [coGrothendieckMapIso_hom_app]
    rfl
  let C := stableMapCurve Y k δ
  let w : L' ⋙ C ≅ R ⋙ stableMapCurve F m β := isoWhiskerRight v C ≪≫ u
  have hw (z) : w.hom.app z = C.map (f z) ≫ u.hom.app z := rfl
  refine ⟨w,?_,?_,?_⟩
  · intro z
    rw [hw,Category.assoc,hb]
    have e := (stableMapCurve_isPullback (Y := Y) (n := k) (β := δ) (z := L'.obj z)
      (w := L.obj z) (f z)).w
    rw [hf] at e
    exact e.trans (Category.comp_id _)
  · intro z
    rw [hw,Category.assoc,ht]
    exact (markedMapCurveMap_cartesian ((stableMapFamily Y k δ).map (f z))).2.2
  · intro z l
    have e := stableMapCurveMark_natural (Y := Y) (n := k) (β := δ) l (z := L'.obj z)
      (w := L.obj z) (f z)
    rw [hf] at e
    have he := e.trans (Category.id_comp (stableMapCurveMark l (L.obj z)).1)
    rw [hw,← Category.assoc]
    exact (congrArg (fun p => p ≫ u.hom.app z) he).trans (hm z l)

end HodgeAtoms.Stack
