module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

/-- The universal-curve product package, with the restriction isomorphisms along the
given slice inclusions retained. -/
theorem curveModelExistsUniversalCurveProduct (n : ℕ) (S : Scheme.{0})
    {iB : prestableCurveStack n S ⟶
      (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S))}
    {iC : ((universalPrestableCurve.{0} n).over S) ⟶
      (Over.forget S).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over S))}
    (hiB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    (hiC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over S) iC) :
    ∃ (b : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
      (c : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
        (universalPrestableCurve.{0} n).data.curve)
      (_ : sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver S) ≫ b ≅
        c ≫ (universalPrestableCurve.{0} n).data.projection),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (fib[b,T].prod' fib[sliceToBase (prestableCurveStack n S),T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod'
        fib[sliceToBase ((universalPrestableCurve.{0} n).over S),T]).IsEquivalence) ∧
      Nonempty (iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ 𝟙 _) ∧
      Nonempty (iC ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft c ≅ 𝟙 _) := by
  let D := (universalPrestableCurve.{0} n).data
  let q₀ := (universalPrestableCurve.{0} n).projectionOver S
  obtain ⟨b, ⟨ib⟩⟩ := exists_extension_of_sliceInclusion (V := markedCurveStack n)
    (markedCurveStack_isGroupoid n) hiB (𝟙 (prestableCurveStack n S))
  obtain ⟨c, ⟨hc⟩⟩ := exists_extension_of_sliceInclusion (V := D.curve)
    (fun U => D.isGroupoid U.unop) hiC (𝟙 ((universalPrestableCurve.{0} n).over S))
  obtain ⟨hB₀, εb, hεb, -, -⟩ := exists_sliceExtension_value hiB b
    (𝟙 (prestableCurveStack n S)) ib
  obtain ⟨hC₀, εc, hεc, -, -⟩ := exists_sliceExtension_value hiC c
    (𝟙 ((universalPrestableCurve.{0} n).over S)) hc
  obtain ⟨iq, -⟩ := exists_sliceExtensionMap_square hiC hiB q₀ hC₀ hB₀
  obtain ⟨e, -⟩ := exists_restriction_cell_values (E := D.curve) (G := markedCurveStack n)
    D.projection S hiC (sliceExtensionMap q₀) iq c hc b ib hC₀ hB₀ εc hεc εb hεb
  exact ⟨b, c, e, sliceExtension_restriction_product (markedCurveStack n) S hiB b ⟨ib⟩,
    sliceExtension_restriction_product D.curve S hiC c ⟨hc⟩, ⟨ib⟩, ⟨hc⟩⟩

end HodgeAtoms.Stack
