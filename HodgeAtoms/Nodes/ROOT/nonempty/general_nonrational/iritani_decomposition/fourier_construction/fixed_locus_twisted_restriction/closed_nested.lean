module

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_push
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.fundamental_chow_pushforward_iso

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A closed class inside a closed substack pushes to the class defined
by the same membership conditions in the ambient stack. -/
theorem bigJFixed_closed_nested {K : Type} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (C : ClosedSubstack X.X) (hC : IsSeparatedDMFiniteType (C.toStackOver X))
    (hi : IsProperMorphismDMStacks hC hX (C.inclusionOver X))
    (D : ClosedSubstack C.toStack) (V : ClosedSubstack X.X)
    (h : ∀ T x, V.objects.prop T x ↔ ∃ hx : C.objects.prop T x, D.objects.prop T ⟨x,hx⟩)
    (d : ℤ) :
    chowProperPushforward K d hC hX (C.inclusionOver X) hi
      (closedSubstackFundamentalChowClass (C.toStackOver X) hC D d) =
      closedSubstackFundamentalChowClass X hX V d := by
  let Y := C.toStackOver X
  let Z := D.toStackOver Y
  let i := C.inclusionOver X
  let j := D.inclusionOver Y
  let g : StackOver.Hom Z X := show Z.toOver ⟶ X.toOver from j ≫ i
  have hZ := isSeparatedDMFiniteType_closedSubstack Y hC D
  have hj := closedSubstack_inclusionOver_isProper hC D hZ
  have hg := dmStackProperComposition hZ hC hX j i hj hi
  obtain ⟨S,e,he,eq,mem⟩ := closedSubstack_of_stackClosedImmersion g
    (closedImmersionCompositionOnStacks j.left i.left D.isClosedImmersion C.isClosedImmersion)
  have hsv : S = V := by
    apply le_antisymm
    · apply ClosedSubstack.le_iff.mpr
      intro T x hx
      obtain ⟨y,⟨a⟩⟩ := (mem T.as.unop x).mp hx
      let _ := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (V.objects.prop T).prop_of_iso a ((h T y.obj.obj).mpr ⟨y.obj.property,y.property⟩)
    · apply ClosedSubstack.le_iff.mpr
      intro T x hx
      obtain ⟨p,q⟩ := (h T x).mp hx
      exact (mem T.as.unop x).mpr ⟨⟨⟨x,p⟩,q⟩,⟨Iso.refl _⟩⟩
  subst S
  have hV := isSeparatedDMFiniteType_closedSubstack X hX V
  have hv := closedSubstack_inclusionOver_isProper hX V hV
  have ep := (equiv_isProper_flat_pureDimensionZero hZ hV e he).1
  have iso : (e.left ≫ (V.inclusionOver X).left : Z.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ g.left :=
    eqToIso (congrArg (fun m : StackOver.Hom Z X => m.left) eq)
  have comp := (chowProperPushforward_comp_eq_of_iso hZ hC hX j i g hj hi hg
    ⟨Iso.refl _⟩ d).symm.trans
    (chowProperPushforward_comp_eq_of_iso hZ hV hX e (V.inclusionOver X) g ep hv hg ⟨iso⟩ d)
  have whole (A : StackInGroupoids.{0}) :
      ClosedSubstack.top A = (top_isClosedSubstack A).choose := by
    apply le_antisymm
    · apply ClosedSubstack.le_iff.mpr
      intro T x _
      rw [(top_isClosedSubstack A).choose_spec]
      trivial
    · apply ClosedSubstack.le_iff.mpr
      intro T x _
      rw [ClosedSubstack.top_objects_prop]
      trivial
  have push : chowProperPushforward K d hZ hV e ep
      (closedSubstackFundamentalChowClass Z hZ (ClosedSubstack.top _) d) =
      closedSubstackFundamentalChowClass (V.toStackOver X) hV (ClosedSubstack.top _) d := by
    rw [whole, whole]
    exact closedSubstackFundamentalChow_pushforward_iso hZ hV e ep he d
  have a := LinearMap.congr_fun comp (closedSubstackFundamentalChowClass Z hZ (ClosedSubstack.top _) d)
  simp only [LinearMap.comp_apply, push] at a
  exact (congrArg (chowProperPushforward K d hC hX i hi)
    (bigJFixed_closed_push hC D hZ hj d).symm).trans (a.trans (bigJFixed_closed_push hX V hV hv d))

end HodgeAtoms
