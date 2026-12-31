module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.morphism_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A classifying map from the slice extension of the stack of prestable curves over `B` to the
stack of all prestable curves, under which the universal curve over `B` is the pullback of the
universal curve: a scheme over the extension has the same curve computed either way. -/
theorem exists_universalCurveSlice_classifying (B : Scheme.{0}) (n : ℕ) :
    ∃ (iB : prestableCurveStack n B ⟶ (Over.forget B).op.toPseudofunctor.comp
        (sliceExtension (prestableCurveStack n B)))
      (b : sliceExtension (prestableCurveStack n B) ⟶ markedCurveStack n),
      IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n B) iB ∧
      Nonempty (iB ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft b ≅ 𝟙 _) ∧
      ∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶
          sliceExtension (prestableCurveStack n B))
        (R : SpaceRep (universalPrestableCurve.{0} n).data.projection (t ≫ b)),
        ∃ (R' : SpaceRep (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)) t)
          (e : R'.space ≅ R.space), e.hom ≫ R.toBase = R'.toBase := by
  obtain ⟨iB, hB⟩ := exists_isSliceInclusion (prestableCurveStack n B)
  obtain ⟨iC, hC⟩ := exists_isSliceInclusion ((universalPrestableCurve.{0} n).over B)
  obtain ⟨b, ⟨ib⟩⟩ := exists_extension_of_sliceInclusion (V := markedCurveStack.{0} n)
    (fun U => (universalPrestableCurve.{0} n).data.base_isGroupoid U.unop) hB
    (𝟙 (prestableCurveStack n B))
  obtain ⟨iq⟩ := sliceInclusion_mapIso ((universalPrestableCurve.{0} n).projectionOver B) hC hB
  refine ⟨iB, b, hB, ⟨ib⟩, fun T t R => ?_⟩
  exact spaceRep_sliceBaseChange (S := B) (universalPrestableCurve.{0} n).data.projection
    (universalPrestableCurve.{0} n).data.isGroupoid
    (universalPrestableCurve.{0} n).data.base_isGroupoid
    (fun _ => ⟨fun {_ _} _ _ h => Functor.Elements.hom_ext h⟩)
    iC iB _ b ib iq hC hB t R

/-- Over any base scheme the universal prestable curve is representable by algebraic spaces,
proper, flat and locally of finite presentation over the stack of prestable curves. -/
theorem universalCurveSlice_isRepresentableWith (B : Scheme.{0}) (n : ℕ) :
    IsRepresentableWith (fun _ _ q => IsProperHom q ∧ HoldsViaSome @Flat q ∧
      HoldsViaSome @LocallyOfFinitePresentation q)
      (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)) := by
  obtain ⟨iB, b, -, -, h⟩ := exists_universalCurveSlice_classifying B n
  refine ⟨fun W => sliceExtension_isGroupoid
      (fun U => (universalPrestableCurve.{0} n).data.isGroupoid _) W,
    fun W => sliceExtension_isGroupoid
      (fun U => (universalPrestableCurve.{0} n).data.base_isGroupoid _) W, fun T t => ?_⟩
  obtain ⟨R, hp, hf, hl⟩ :=
    (UniversalPrestableCurve.isRepresentable (universalPrestableCurve.{0} n)).2.2 T (t ≫ b)
  obtain ⟨R', e, he⟩ := h T t R
  refine ⟨R', (isProperHom_iff_of_iso e he).2 hp, ?_, ?_⟩
  · rw [← he]; exact (holdsViaSome_comp_iso_iff_aux e R.toBase).2 hf
  · rw [← he]; exact (holdsViaSome_comp_iso_iff_aux e R.toBase).2 hl

end HodgeAtoms.Stack
