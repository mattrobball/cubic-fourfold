module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import TauCeti.CategoryTheory.Sites.Descent.Over

/-! # The prestable curves over a scheme as a product

The stack of prestable curves over a scheme `S` and its universal curve, extended to all schemes,
are the products of the stack of marked curves over all schemes and its universal curve with `S`. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- There are maps `b` and `c` from the prestable curves over `S` and their universal curve to those
over all schemes, compatible with the projections, which together with the structure maps to `S`
make them products with `S`. -/
theorem exists_universalCurve_product (n : ℕ) (S : Scheme.{0}) :
    ∃ (b : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
      (c : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
        (universalPrestableCurve.{0} n).data.curve)
      (_ : sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver S) ≫ b ≅
        c ≫ (universalPrestableCurve.{0} n).data.projection),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (fib[b,T].prod' fib[sliceToBase (prestableCurveStack n S),T]).IsEquivalence) ∧
      ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod'
        fib[sliceToBase ((universalPrestableCurve.{0} n).over S),T]).IsEquivalence := by
  let D := (universalPrestableCurve.{0} n).data
  let q₀ := (universalPrestableCurve.{0} n).projectionOver S
  obtain ⟨iB, hiB⟩ := exists_isSliceInclusion (prestableCurveStack n S)
  obtain ⟨iC, hiC⟩ := exists_isSliceInclusion ((universalPrestableCurve.{0} n).over S)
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
    sliceExtension_restriction_product D.curve S hiC c ⟨hc⟩⟩

/-- There are a stack `B` with maps `b` to the stack of marked curves and `s` to `S`, and a stack `C`
with maps `c` to its universal curve and `t` to `S`, which make them products with `S`, and a map
`q : C ⟶ B` over `S` compatible with the projection of the universal curve. -/
theorem exists_curveStack_product (n : ℕ) (S : Scheme.{0}) :
    ∃ (B C : StackInGroupoids.{0}) (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
      (s : StackInGroupoids.Hom B (schemeStack S))
      (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
      (t : StackInGroupoids.Hom C (schemeStack S)) (q : StackInGroupoids.Hom C B)
      (_ : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c,T].prod' fib[t,T]).IsEquivalence) ∧
      Nonempty (Cell(C, schemeStack S; q ≫ s, t)) := by
  let D := (universalPrestableCurve.{0} n).data
  have hBG (V : (Over S)ᵒᵖ) : IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩) :=
    markedCurveStack_isGroupoid n (op V.unop.left)
  have hCG (V : (Over S)ᵒᵖ) : IsGroupoid (((universalPrestableCurve.{0} n).over S).obj ⟨V⟩) :=
    D.isGroupoid V.unop.left
  have h₁ : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology := markedCurveStack_isStack n
  have h₂ : D.curve.IsStack Scheme.fppfTopology := (universalPrestableCurve.{0} n).isStack
  have hBS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S) :=
    inferInstanceAs (((markedCurveStack.{0} n).over S).IsStack (Scheme.fppfTopology.over S))
  have hCS : ((universalPrestableCurve.{0} n).over S).IsStack (Scheme.fppfTopology.over S) :=
    inferInstanceAs ((D.curve.over S).IsStack (Scheme.fppfTopology.over S))
  obtain ⟨b, c, e, hb, hc⟩ := exists_universalCurve_product n S
  exact ⟨(StackOver.ofSlice (prestableCurveStack n S) hBG hBS).X,
    (StackOver.ofSlice ((universalPrestableCurve.{0} n).over S) hCG hCS).X,
    b, sliceToBase (prestableCurveStack n S), c,
    sliceToBase ((universalPrestableCurve.{0} n).over S),
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver S), e, hb, hc,
    ⟨eqToIso (sliceExtensionMap_comp_sliceToBase _)⟩⟩

end HodgeAtoms.Stack
