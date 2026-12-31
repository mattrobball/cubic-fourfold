module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.change_image
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- A relative stable-map family lifts through a closed change of target when
its base coordinate lifts. -/
@[blueprint "HodgeAtoms.Stack.stableMapTargetChange_lift"]
theorem stableMapTargetChange_lift {B B' : Scheme.{0}}
    (i : B' ⟶ B) [Mono i] (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (p' : V'.scheme ⟶ B') (u : V'.scheme ⟶ V.scheme)
    [Mono u] (sq : IsPullback u p' p i) (n : ℕ)
    (α : sliceExtension (stableMapSlicePseudofunctor p' n) ⟶
        sliceExtension (stableMapSlicePseudofunctor p n))
    (hα : IsStableMapTargetChange (Over.mk p) (Over.mk p') i u n α)
    {X : SchPseudofunctor.{0}}
    (θ : X ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
    (η : X ⟶ (schemeStack B').toSchPseudofunctor)
    (e : θ ≫ sliceToBase (stableMapSlicePseudofunctor p n) ≅ η ≫ schemeStackMap i) :
    ∃ a : X ⟶ sliceExtension (stableMapSlicePseudofunctor p' n),
      Nonempty (a ≫ α ≅ θ) := by
  obtain ⟨ff,ess⟩ := stableMapTargetChange_image i V V' p p' u sq n α hα
  refine exists_strongTrans_lift_of_fullyFaithful θ α (fun T => ?_) ?_
  · have := (ff T.as.unop).1
    have := (ff T.as.unop).2
    exact Functor.FullyFaithful.ofFullyFaithful _
  rintro ⟨T⟩ x
  let z := (θ.app ⟨T⟩).toFunctor.obj x
  let g : T.unop ⟶ B' := pt (yoneda.obj B') ((η.app ⟨T⟩).toFunctor.obj x)
  have ht : SliceExtension.g (F := stableMapSlicePseudofunctor p n) z = g ≫ i :=
    congrArg (pt (yoneda.obj B))
      (eq_of_hom_schemeFibre ((e.hom.as.app ⟨T⟩).toNatTrans.app x))
  let y : z.val.base.left ⟶ B' := eqToHom z.property ≫ g
  have hy : y ≫ i = z.val.base.hom := by
    dsimp only [y]
    rw [Category.assoc, ← ht]
    exact eqToHom_comp_sliceExtension_g z
  apply ess T.unop z y hy
  rw [hy, pullback.condition, ← Category.assoc, z.val.fiber.obj.of.obj.w]

end HodgeAtoms.Stack
