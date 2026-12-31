module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.compat
import HodgeAtoms.Nodes.Concepts.torus_fixed_colimit_noetherian_chart.chart_descent

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A map from a slice stack whose values lift at possibly different fixed stages
factors through the reparametrized fixed stack of stable maps. -/
theorem stableMapFixed_lift_of_slice
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    (hT : IsSplitTorusOver T) (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (Z : FppfSliceStack S) (α : Z.val ⟶ X.stack.val),
      (∀ (U : Over S) (z : Z.val.obj ⟨op U⟩), ∃ i : TorusReparametrizations T,
        (HomotopyFixedFiber.evaluateToFiber i.overTarget X.action U).essImage
          ((α.app ⟨op U⟩).toFunctor.obj z)) →
      ∃ ψ : StackOver.Hom (StackOver.ofSlice Z.val Z.property.1 Z.property.2) R.stackOver,
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (ψ.left.vcomp R.toOriginalOver.left)
          (StackOver.ofSliceMap Z.property.1 X.stack.property.1 Z.property.2 X.stack.property.2 α).left) := by
  intro X R Z α h
  have := (torusReparametrizations_isFiltered hT).1
  refine exists_factor_closedImmersion R.toOriginalOver
    (stableMapFixedStack_closedImmersion 1 Y n β R)
    (StackOver.ofSliceMap Z.property.1 X.stack.property.1 Z.property.2 X.stack.property.2 α) ?_
  intro V x
  obtain ⟨g, z, hz⟩ := exists_inclFibre_obj_eq (F := Z.val) x
  subst x
  obtain ⟨i, hi⟩ := h (Over.mk g) z
  obtain ⟨w, ⟨hw⟩⟩ := (R.stages.stage_lift_iff i g
    ((α.app ⟨op (Over.mk g)⟩).toFunctor.obj z)).mpr (by
      rw [← R.stages.forget_essImage] at hi
      exact hi)
  obtain ⟨e, he⟩ := StackOver.ofSliceMap_comparison Z.property.1 X.stack.property.1
    Z.property.2 X.stack.property.2 α
  obtain ⟨a⟩ := nonempty_inclFibre_iso_of_comparison Z.property.1 X.stack.property.1
    Z.property.2 X.stack.property.2 α _ e he V g z
  refine ⟨(R.stageToColimitOver i).left.app ⟨op V⟩ |>.toFunctor.obj w, ⟨?_⟩⟩
  let θ := (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{0, 1}
    (⟨op V⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)).toPrelaxFunctor.map₂Iso
      (Classical.choice (R.stageEvaluationIso i))
  exact (Cat.Hom.toNatIso θ).app w ≪≫ hw ≪≫ a.symm

end HodgeAtoms
