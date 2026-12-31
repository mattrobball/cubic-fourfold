module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique

public section

open CategoryTheory AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Paste the slice inclusion square for β with the given comparison for p. -/
theorem sliceExtensionMap_paste_inclusion {S : Scheme.{0}}
    {F G B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (β : F ⟶ G) (p₀ : G ⟶ B) (p : sliceExtension G ⟶ sliceExtension B)
    (i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F))
    (j : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G))
    (k : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B))
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (hj : IsSliceInclusion.{1, 0, 0, 1} G j)
    (ip : j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ k) :
    Nonempty (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (sliceExtensionMap β ≫ p) ≅
      (β ≫ p₀) ≫ k) := by
  obtain ⟨a⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hi hj β
    (sliceExtensionMap β) (sliceMap_isCoherentSliceComparison β)
  let abs := (Over.forget S).op.toPseudofunctor
  exact ⟨whiskerLeftIso i (abs.whiskerLeftComp (sliceExtensionMap β) p) ≪≫
    (associator i (abs.whiskerLeft (sliceExtensionMap β)) (abs.whiskerLeft p)).symm ≪≫
    whiskerRightIso a (abs.whiskerLeft p) ≪≫
    associator β j (abs.whiskerLeft p) ≪≫
    whiskerLeftIso β ip ≪≫
    (associator β p₀ k).symm⟩

end HodgeAtoms.Stack
