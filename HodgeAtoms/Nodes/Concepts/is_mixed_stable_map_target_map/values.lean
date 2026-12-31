module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_target_values
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

/-! # The target map at an arbitrary point

The target map of a family of stable maps is defined by its values at the points whose stable map
and whose point of the universal curve are given over the same structure map. Its value at an
arbitrary point is given by the same rule, read in the stack of marked curves over all schemes: the
section, carried to the curve of the stable map, followed by the stable map. -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Let `p₀` and `q₀` be the maps from the stable maps to `Y` over `B` and from the universal curve
to the prestable curves over `B`, extended to all schemes. There are maps `b` and `c₁` from the
prestable curves over `B` and their universal curve to those over all schemes, which make them
products with `B`, a comparison `e` of the projections, and an identification `τ` of the curves,
such that the following holds. If `F` is the target map of a family `Φ` of stable maps, then the
value of `F` at every point of its universal curve is the section defined by the point, carried to
the curve of the stable map by `e` and `τ`, followed by the stable map. -/
theorem exists_mixedTarget_values {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj]
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n) :
    ∃ (b : sliceExtension (prestableCurveStack n B) ⟶ markedCurveStack n)
      (c₁ : sliceExtension ((universalPrestableCurve.{0} n).over B) ⟶
        (universalPrestableCurve.{0} n).data.curve)
      (e : sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B) ≫ b ≅
        c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
      (τ : ∀ x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[sliceExtensionMap p₀ ≫ b,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total),
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (fib[b,T].prod' fib[sliceToBase (prestableCurveStack n B),T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₁,T].prod'
        fib[sliceToBase ((universalPrestableCurve.{0} n).over B),T]).IsEquivalence) ∧
      (∀ (x y : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (sliceExtensionMap p₀ ≫ b)).map f) ≫
            (τ y).hom =
          (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap (stableMapObjectProperty Y.hom n)
            ((sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)).map f))) ∧
      (∀ x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck,
        (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
          (MarkedCurveSections.familyOf (T := x.base)
            (fib[sliceExtensionMap p₀ ≫ b,⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
      (∀ (x : (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck) (i : Fin n),
        yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
            (fib[sliceExtensionMap p₀ ≫ b,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
          yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
      ∀ {M : SchPseudofunctor.{0}} (Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
        (F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
          (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).StrongTrans
            (schemeStack Y.left).toSchPseudofunctor), IsMixedStableMapTargetMap Y n Φ p₀ mp F →
        ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩)
          (c : (sliceExtension ((universalPrestableCurve.{0} n).over B)).obj ⟨op T⟩)
          (j : fib[Φ ≫ sliceExtensionMap p₀,⟨op T⟩].obj m ≅
            fib[sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B),⟨op T⟩].obj c),
          (fib[F,⟨op T⟩].obj ⟨m, c, j⟩).down.as =
            yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
              (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
                fib[b,⟨op T⟩].map j.inv)).left.hom ≫ (τ ⟨T, fib[Φ,⟨op T⟩].obj m⟩).hom) ≫
              (fib[Φ,⟨op T⟩].obj m).1.fiber.obj.of.obj.map ≫
                pullback.fst Y.hom (fib[Φ,⟨op T⟩].obj m).1.base.hom := by
  let P := stableMapObjectProperty Y.hom n
  let q₀ := (universalPrestableCurve.{0} n).projectionOver B
  have hG (V : (Over B)ᵒᵖ) : IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩) :=
    markedCurveStack_isGroupoid n (op V.unop.left)
  obtain ⟨iM, hiM⟩ := exists_isSliceInclusion P.fullsubcategory
  obtain ⟨iB, hiB⟩ := exists_isSliceInclusion (prestableCurveStack n B)
  obtain ⟨iC, hiC⟩ := exists_isSliceInclusion ((universalPrestableCurve.{0} n).over B)
  obtain ⟨b, ⟨ib⟩⟩ := exists_extension_of_sliceInclusion (V := markedCurveStack n)
    (markedCurveStack_isGroupoid n) hiB (𝟙 (prestableCurveStack n B))
  obtain ⟨ip, hip⟩ := exists_sliceExtensionMap_square hiM hiB p₀
    (fun T g ξ => congrArg (fun G => G.obj ξ) (hiM.choose (Over.mk g)))
    (fun T g A => congrArg (fun G => G.obj A) (hiB.choose (Over.mk g)))
  obtain ⟨iq, hiq⟩ := exists_sliceExtensionMap_square hiC hiB q₀
    (fun T g ξ => congrArg (fun G => G.obj ξ) (hiC.choose (Over.mk g)))
    (fun T g A => congrArg (fun G => G.obj A) (hiB.choose (Over.mk g)))
  obtain ⟨hM₀, hB₀, hC₀, εp, εq, c₁, e, τ, hεp, hεq, hb, hc, h1, h2, h3, hv⟩ :=
    exists_family_target_values P p₀ mp hG hiM hiB hiC (sliceExtensionMap p₀)
      (sliceExtensionMap q₀) ip iq b ib
  refine ⟨b, c₁, e, τ, hb, hc, h1, h2, h3, fun {M} Φ F hF T m c j => ?_⟩
  refine hv T (fib[Φ,⟨op T⟩].obj m) (fun c j => (fib[F,⟨op T⟩].obj ⟨m, c, j⟩).down.as)
    (fun g ξ a c α => ?_) c j
  have hp : εp T g ξ = eqToIso (sliceMap_obj_inclFibre_eq p₀ T g ξ) :=
    Iso.ext ((hεp T g ξ).trans (hip T g ξ))
  have hq : εq T g c = eqToIso (sliceMap_obj_inclFibre_eq q₀ T g c) :=
    Iso.ext ((hεq T g c).trans (hiq T g c))
  exact (congrArg₂ (fun r s => (fib[F,⟨op T⟩].obj ⟨m, (inclFibre T g).obj c,
    fib[sliceExtensionMap p₀,⟨op T⟩].mapIso a ≪≫ r ≪≫ (inclFibre T g).mapIso α ≪≫
      Iso.symm s⟩).down.as) hp hq).trans (hF.apply T g ξ m a c α)

end HodgeAtoms
