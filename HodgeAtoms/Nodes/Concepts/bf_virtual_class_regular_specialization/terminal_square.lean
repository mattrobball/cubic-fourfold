module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import TauCeti.CategoryTheory.Bicategory.Basic

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Solve for the chart triangle when the change of base is the identity. -/
theorem regularSpecialization_solvePasting {B : Type*} [Bicategory B]
    {a b : B} {f f' g h : a ⟶ b} (u : f ≅ f') (v : g ≫ 𝟙 b ≅ h) (t : f ≫ 𝟙 b ≅ h) :
    ∃ w : f' ≅ g, whiskerRightIso (u ≪≫ w) (𝟙 b) ≪≫ v = t := by
  refine ⟨u.symm ≪≫ (ρ_ f).symm ≪≫ t ≪≫ v.symm ≪≫ ρ_ g, ?_⟩
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  simp

/-- After changing source to the chart, the same immersion gives a chart with
terminal point. The comparison is the identity on both schemes. -/
theorem regularSpecialization_terminalSquare {X B : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (W : RelativeConeEmbeddingChart p)
    (q : (schemeStack W.U).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (e : W.toSource ≫ p ≅ q ≫ 𝟙 B.toSchPseudofunctor) :
    ∃ (C : RelativeConeEmbeddingChart q)
      (sq : RelativeChartSquare (p := p) (p' := q) (g := W.toSource)
        (i := 𝟙 B.toSchPseudofunctor) e W C),
      Nonempty (IsTerminal C.point) ∧ IsIso sq.h ∧ IsIso sq.r := by
  have hid (U : Scheme.{0}) : schemeStackMap (𝟙 U) = 𝟙 (schemeStack U).toSchPseudofunctor :=
    strongTrans_ofPresheaf_ext (P := yoneda.obj U) _ _ fun _ φ => Category.comp_id φ.down.as
  let a := 𝟙 (schemeStack W.U).toSchPseudofunctor
  let b := 𝟙 B.toSchPseudofunctor
  let g : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let y : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
  let j := ofPresheafHom (yoneda.map W.i)
  let make := fun (w : j ≫ y ≅ a ≫ q) =>
    (⟨W.U, a, (schemeStack_id_isRepresentableWith W.U).1, W.P, y, W.smooth,
      W.i, W.isClosedImmersion, w⟩ : RelativeConeEmbeddingChart q)
  let C := make (W.overTarget ≪≫ e ≪≫ ρ_ q ≪≫ (λ_ q).symm)
  let c₁ : a ≫ g ≅ schemeStackMap (𝟙 W.U) ≫ g := whiskerRightIso (eqToIso (hid W.U).symm) g
  let c₂ : y ≫ b ≅ schemeStackMap (𝟙 W.P) ≫ y :=
    ρ_ y ≪≫ (λ_ y).symm ≪≫ whiskerRightIso (eqToIso (hid W.P).symm) y
  let pb := IsPullback.id_vert W.i
  let t := chartPastingIsoB (g := g) (i := b) W C (𝟙 W.U) (𝟙 W.P) pb c₁ c₂
  let u := whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def W.i)) y
  let v := α_ a q b ≪≫ whiskerLeftIso a e.symm ≪≫ (α_ a g p).symm
  obtain ⟨w, hw⟩ := regularSpecialization_solvePasting u v t
  have hp : chartPastingIsoA (g := g) (i := b) e W (make w) =
      chartPastingIsoB (g := g) (i := b) W (make w) (𝟙 W.U) (𝟙 W.P) pb c₁ c₂ := by
    rw [chartPastingIsoA_def, chartPastingIsoB_def]
    dsimp only [t] at hw
    rw [chartPastingIsoB_def] at hw
    exact hw
  refine ⟨make w, ⟨𝟙 W.U, 𝟙 W.P, inferInstanceAs (Flat (𝟙 W.P)), pb, c₁, c₂, hp⟩,
    nonempty_isTerminal_schemeStack_id W.U, inferInstanceAs (IsIso (𝟙 W.U)),
    inferInstanceAs (IsIso (𝟙 W.P))⟩

end HodgeAtoms.Stack
