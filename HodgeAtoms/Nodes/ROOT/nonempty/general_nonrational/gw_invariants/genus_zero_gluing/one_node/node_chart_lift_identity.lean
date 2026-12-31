module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

theorem nodeChartLiftIdentity {Y U : Scheme.{0}} {B D : StackInGroupoids.{0}}
    {b : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {w : (schemeStack Y).toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {q : Y ⟶ U} {d : (schemeStack U).toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {δ : w ≫ b ≅ schemeStackMap q ≫ d}
    (hw : IsTwoCartesianWithCell (F := B) (X := D) (F' := schemeStack Y)
      (X' := schemeStack U) b d w (schemeStackMap q) δ)
    (l : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (c : 𝟙 D.toSchPseudofunctor ≅ l ≫ b) :
    ∃ j : U ⟶ Y,
      let z : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := schemeStackMap j
      let r : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := schemeStackMap q
      let t : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
      ∃ (α : z ≫ w ≅ d ≫ l) (β : z ≫ r ≅ t),
        IsTwoCartesian (A := schemeStack U) (B := D) (C := schemeStack Y) (D := B) d z l w ∧
        ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (schemeStack U).toSchPseudofunctor.obj V),
          (b.app V).toFunctor.map (cellAt α.hom V x) ≫
          cellAt c.inv V ((d.app V).toFunctor.obj x) =
          cellAt δ.hom V ((z.app V).toFunctor.obj x) ≫
          (d.app V).toFunctor.map (cellAt β.hom V x) := by
  have hv := withCell_symm (HodgeAtoms.isTwoCartesianWithCell_identity (X := schemeStack U) (S := D) d)
  let θ := α_ d l b ≪≫ Bicategory.whiskerLeftIso d c.symm ≪≫ ρ_ d ≪≫ (λ_ d).symm
  obtain ⟨z,α,β,h⟩ := exists_lift_of_withCell hw (d ≫ l) (𝟙 (schemeStack U).toSchPseudofunctor) θ
  obtain ⟨j,⟨e⟩⟩ := exists_schemeStackMap_iso z
  have hz := hom_schemeStack_eq_of_iso (X := schemeStack U) (S := Y) e
  subst z
  have hh (V) (x : (schemeStack U).toSchPseudofunctor.obj V) :
      cellAt θ.hom V x = cellAt c.inv V ((d.app V).toFunctor.obj x) := by
    change 𝟙 _ ≫ cellAt c.inv V ((d.app V).toFunctor.obj x) ≫ 𝟙 _ ≫ 𝟙 _ = _
    simp
  refine ⟨j,α,β,isTwoCartesian_of_withCell (withCell_cancel hw hv (e := l)
    (e₁ := schemeStackMap j) c.inv β.hom α.symm ?_), fun V x => by rw [← hh]; exact h V x⟩
  intro V x
  rw [← h, ← Category.assoc, ← Functor.map_comp]
  change (b.app V).toFunctor.map (cellAt α.symm.hom V x ≫ cellAt α.symm.inv V x) ≫ _ = _
  have hi : cellAt α.symm.hom V x ≫ cellAt α.symm.inv V x = 𝟙 _ := by
    exact congrArg (fun t => cellAt t V x) α.symm.hom_inv_id
  rw [hi, CategoryTheory.Functor.map_id, Category.id_comp, hh]
  change _ = _ ≫ 𝟙 _ ≫ 𝟙 _
  simp

end HodgeAtoms.Stack
