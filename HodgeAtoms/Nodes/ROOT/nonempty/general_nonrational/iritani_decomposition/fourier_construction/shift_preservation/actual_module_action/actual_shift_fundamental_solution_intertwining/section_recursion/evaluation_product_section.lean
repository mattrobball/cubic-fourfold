module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.scheme_action_differentials
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A torus point determines a section of the projection onto a scheme.
Its restriction along any evaluation is determined by the two coordinates. -/
theorem fixedEvaluationProductSection {S : Scheme.{0}} (G Y : Over S)
    [GrpObj G] [ModObj G Y] (s : 𝟙_ (Over S) ⟶ G) :
    let Q := schemeStack (G ⊗ Y).left
    let p := schemeStackMap (snd G Y).left
    let a := schemeStackMap γ[G, Y].left
    let r := schemeStackMap (fst G Y).left
    let g := schemeStackMap ((toUnit Y ≫ s) • (𝟙 Y)).left
    ∃ σ : StackInGroupoids.Hom (schemeStack Y.left) Q,
      σ.vcomp r = schemeStackMap (Y.hom ≫ s.left) ∧
      σ.vcomp p = Pseudofunctor.StrongTrans.id (schemeStack Y.left).toSchPseudofunctor ∧
      σ.vcomp a = g ∧
      ∀ (F : Over S) (i : F ⟶ Y) (v : StackInGroupoids.Hom (schemeStack F.left) Q),
        v.vcomp r = schemeStackMap (F.hom ≫ s.left) →
        v.vcomp p = schemeStackMap i.left →
        v = (schemeStackMap i.left).vcomp σ := by
  intro Q p a r g
  let l := lift (toUnit Y ≫ s) (𝟙 Y)
  let σ := schemeStackMap l.left
  have hl : l.left ≫ (fst G Y).left = Y.hom ≫ s.left := by
    change (l ≫ fst G Y).left = _
    rw [show l ≫ fst G Y = toUnit Y ≫ s from lift_fst _ _, Over.comp_left, Over.toUnit_left]
  have hr : σ.vcomp r = schemeStackMap (Y.hom ≫ s.left) := by
    unfold σ r
    rw [← schemeStackMap_comp_eq, hl]
  have hp : σ.vcomp p = schemeStackMap (𝟙 Y.left) := by
    have h : l.left ≫ (snd G Y).left = 𝟙 Y.left := congrArg Over.Hom.left (lift_snd _ _)
    unfold σ p
    rw [← schemeStackMap_comp_eq, h]
  refine ⟨σ, hr, hp.trans Stack.schemeStackMap_id_eq, ?_, ?_⟩
  · unfold σ a g
    rw [← schemeStackMap_comp_eq, Hom.smul_def]
    rfl
  intro F i v hv hw
  have h₁ : v.vcomp r = ((schemeStackMap i.left).vcomp σ).vcomp r := by
    rw [hv, strongTrans_vcomp_assoc, hr, ← schemeStackMap_comp_eq, ← Category.assoc, i.w]
  have h₂ : v.vcomp p = ((schemeStackMap i.left).vcomp σ).vcomp p := by
    rw [hw, strongTrans_vcomp_assoc, hp, ← schemeStackMap_comp_eq, Category.comp_id]
  apply schemeStackHom_eq_of_obj_eq
  intro U x
  apply Limits.pullback.hom_ext
  · have h := congrArg (fun f : StackInGroupoids.Hom (schemeStack F.left) (schemeStack G.left) =>
      ((f.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩).down.as) h₁
    exact h
  · have h := congrArg (fun f : StackInGroupoids.Hom (schemeStack F.left) (schemeStack Y.left) =>
      ((f.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩).down.as) h₂
    exact h

end HodgeAtoms
