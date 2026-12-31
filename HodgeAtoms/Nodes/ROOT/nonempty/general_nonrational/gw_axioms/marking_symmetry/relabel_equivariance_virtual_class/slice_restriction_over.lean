module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A map between slice extensions that restricts to a map on the slice
preserves the structure maps to the base strictly. -/
theorem StackOver.sliceRestriction_over {S : Scheme.{0}}
    {C B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hCG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨U⟩))
    (hBG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩))
    (hCS : C.IsStack (Scheme.fppfTopology.over S))
    (hBS : B.IsStack (Scheme.fppfTopology.over S))
    {iC : C ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension C)}
    {iB : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    (hiC : IsSliceInclusion.{1, 0, 0, 1} C iC) (hiB : IsSliceInclusion.{1, 0, 0, 1} B iB)
    (q₀ : C ⟶ B) (q : sliceExtension C ⟶ sliceExtension B)
    (iq : iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft q ≅ q₀ ≫ iB) :
    q.vcomp (StackOver.ofSlice B hBG hBS).toBase = (StackOver.ofSlice C hCG hCS).toBase := by
  obtain ⟨e⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hiC hiB q₀
    (sliceExtensionMap q₀) (sliceMap_isCoherentSliceComparison q₀)
  let j : q ≅ sliceExtensionMap q₀ := strongTransIsoOfSliceRestriction hiC (iq ≪≫ e.symm)
  apply strongTrans_eq_of_pt
  intro T x
  change SliceExtension.g ((q.app ⟨op T⟩).toFunctor.obj x) = SliceExtension.g x
  exact (SliceExtension.g_eq_of_hom ((j.hom.as.app ⟨op T⟩).toNatTrans.app x)).trans
    (sliceExtensionMap_app_g q₀ T x)

end HodgeAtoms.Stack
