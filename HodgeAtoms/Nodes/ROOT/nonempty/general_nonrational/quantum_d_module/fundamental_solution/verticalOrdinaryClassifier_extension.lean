module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public section

open CategoryTheory Opposite Bicategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A map from a slice pseudofunctor to the restriction of a groupoid-valued pseudofunctor
extends along a slice inclusion, and the extension lifts to the comparison with families. -/
theorem verticalOrdinaryClassifierExtension
    {C : Type 1} [Category.{0} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {V : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {LiftToFamilies : ((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp W}
    {target : F.comp catULift.{1} ⟶ (Over.forget S).op.toPseudofunctor.comp W}
    {p₀ : F ⟶ (Over.forget S).op.toPseudofunctor.comp V}
    {mp : liftStrongTrans.{1} p₀ ≫ LiftToFamilies ≅ target}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i)
    (hG : IsGroupoidValued V) :
    ∃ (g : sliceExtension F ⟶ V)
      (j : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)),
      IsSliceInclusion.{1, 0, 0, 1} F j ∧
      Nonempty (liftStrongTrans.{1}
        (j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft g) ≫ LiftToFamilies ≅ target) := by
  obtain ⟨g, ⟨e⟩⟩ := exists_extension_of_sliceInclusion (fun U => hG U.unop) hi p₀
  exact ⟨g, i, hi,
    ⟨Bicategory.whiskerRightIso (liftStrongTransIso e) LiftToFamilies ≪≫ mp⟩⟩

end HodgeAtoms
