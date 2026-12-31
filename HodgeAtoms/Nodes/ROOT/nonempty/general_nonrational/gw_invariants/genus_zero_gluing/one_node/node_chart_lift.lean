module

public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

theorem nodeChartLift {X Y U : Scheme.{0}} {A B D : StackInGroupoids.{0}}
    {a : A.toSchPseudofunctor ⟶ D.toSchPseudofunctor} {b : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {v : (schemeStack X).toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {w : (schemeStack Y).toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {p : X ⟶ U} {q : Y ⟶ U} {d : (schemeStack U).toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {ρ : v ≫ a ≅ schemeStackMap p ≫ d} {δ : w ≫ b ≅ schemeStackMap q ≫ d}
    (hv : IsTwoCartesianWithCell (F := A) (X := D) (F' := schemeStack X)
      (X' := schemeStack U) a d v (schemeStackMap p) ρ)
    (hw : IsTwoCartesianWithCell (F := B) (X := D) (F' := schemeStack Y)
      (X' := schemeStack U) b d w (schemeStackMap q) δ)
    (l : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (c : a ≅ l ≫ b) :
    ∃ j : X ⟶ Y,
      let z : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := schemeStackMap j
      let r : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := schemeStackMap q
      let t : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := schemeStackMap p
      ∃ (α : z ≫ w ≅ v ≫ l) (β : z ≫ r ≅ t),
        IsTwoCartesian (A := schemeStack X) (B := A) (C := schemeStack Y) (D := B) v z l w ∧
        ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (schemeStack X).toSchPseudofunctor.obj V),
          (b.app V).toFunctor.map (cellAt α.hom V x) ≫
          cellAt c.inv V ((v.app V).toFunctor.obj x) ≫ cellAt ρ.hom V x =
          cellAt δ.hom V ((z.app V).toFunctor.obj x) ≫
          (d.app V).toFunctor.map (cellAt β.hom V x) := by
  let θ := α_ v l b ≪≫ Bicategory.whiskerLeftIso v c.symm ≪≫ ρ
  obtain ⟨z,α,β,h⟩ := exists_lift_of_withCell hw (v ≫ l) (schemeStackMap p) θ
  obtain ⟨j,⟨e⟩⟩ := exists_schemeStackMap_iso z
  have hz := hom_schemeStack_eq_of_iso (X := schemeStack X) (S := Y) e
  subst z
  have hh (V) (x : (schemeStack X).toSchPseudofunctor.obj V) :
      cellAt θ.hom V x = cellAt c.inv V ((v.app V).toFunctor.obj x) ≫ cellAt ρ.hom V x := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]; rfl
  refine ⟨j,α,β,isTwoCartesian_of_withCell (withCell_cancel hw hv (e := l)
    (e₁ := schemeStackMap j) c.inv β.hom α.symm ?_), fun V x => by rw [← hh]; exact h V x⟩
  intro V x
  rw [← h, ← Category.assoc, ← Functor.map_comp]
  change (b.app V).toFunctor.map (cellAt α.symm.hom V x ≫ cellAt α.symm.inv V x) ≫ _ = _
  have hi : cellAt α.symm.hom V x ≫ cellAt α.symm.inv V x = 𝟙 _ := by
    exact congrArg (fun t => cellAt t V x) α.symm.hom_inv_id
  rw [hi, CategoryTheory.Functor.map_id, Category.id_comp, hh]

end HodgeAtoms.Stack
