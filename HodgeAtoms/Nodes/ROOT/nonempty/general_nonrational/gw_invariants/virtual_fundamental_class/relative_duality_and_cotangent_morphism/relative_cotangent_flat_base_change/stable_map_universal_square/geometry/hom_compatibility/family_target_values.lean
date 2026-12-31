module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_target_value
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value

/-! # The target map of a family, read in the stack of marked curves over all schemes

Marked maps to `Y` over schemes over `S` map to the prestable curves over `S`, with their universal
curve. We choose the comparison with the marked curves over all schemes and describe the curve of a
marked map and the values of a target map in it. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "res[" S "," G "]" =>
  Pseudofunctor.comp (Functor.toPseudofunctor (Functor.op (Over.forget S))) G
local notation "res₁[" S "," f "]" =>
  Pseudofunctor.whiskerLeft (Functor.toPseudofunctor (Functor.op (Over.forget S))) f

/-- Let `p` and `q` be the maps to the prestable curves over `S` from the marked maps with property
`P` and from the universal curve, extended to all schemes. For a map `b` to the marked curves over
all schemes there are a map `c₁` of universal curves, a comparison `e` of the projections and an
identification `τ` of the curves such that the following holds. The prestable curves over `S` and
their universal curve are the products with `S`. If `v` assigns to the points of the curve of a
marked map `A` maps to `Y`, and is given by `A` at the points over the same structure map, then it
is given at all points by the section, `τ` and `A`. -/
theorem exists_family_target_values {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
    (hBG : ∀ V : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩))
    {iM : P.fullsubcategory ⟶ res[S,sliceExtension P.fullsubcategory]}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} P.fullsubcategory iM)
    {iB : prestableCurveStack n S ⟶ res[S,sliceExtension (prestableCurveStack n S)]}
    (hiB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
    {iC : (universalPrestableCurve.{0} n).over S ⟶
      res[S,sliceExtension ((universalPrestableCurve.{0} n).over S)]}
    (hiC : IsSliceInclusion.{1, 0, 0, 1} ((universalPrestableCurve.{0} n).over S) iC)
    (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S))
    (ip : iM ≫ res₁[S,p] ≅ p₀ ≫ iB)
    (iq : iC ≫ res₁[S,q] ≅ (universalPrestableCurve.{0} n).projectionOver S ≫ iB)
    (b : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
    (ib : iB ≫ res₁[S,b] ≅ 𝟙 (prestableCurveStack n S)) :
    ∃ (hM₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
        fib[iM,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ)
      (hB₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : (prestableCurveStack n S).obj ⟨op (Over.mk g)⟩),
        fib[iB,⟨op (Over.mk g)⟩].obj A = (inclFibre T g).obj A)
      (hC₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S)
        (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩),
        fib[iC,⟨op (Over.mk g)⟩].obj c = (inclFibre T g).obj c)
      (εp : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
        fib[p,⟨op T⟩].obj ((inclFibre T g).obj ξ) ≅
          (inclFibre T g).obj (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))
      (εq : ∀ (T : Scheme.{0}) (g : T ⟶ S)
        (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩),
        fib[q,⟨op T⟩].obj ((inclFibre T g).obj c) ≅ (inclFibre T g).obj
          (fib[(universalPrestableCurve.{0} n).projectionOver S,⟨op (Over.mk g)⟩].obj c))
      (c₁ : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
        (universalPrestableCurve.{0} n).data.curve)
      (e : q ≫ b ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
      (τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total),
      (∀ T g ξ, (εp T g ξ).hom = fib[p,⟨op T⟩].map (eqToHom (hM₀ T g ξ).symm) ≫
        (ip.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ eqToHom (hB₀ T g _)) ∧
      (∀ T g c, (εq T g c).hom = fib[q,⟨op T⟩].map (eqToHom (hC₀ T g c).symm) ≫
        (iq.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app c ≫ eqToHom (hB₀ T g _)) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (fib[b,T].prod' fib[sliceToBase (prestableCurveStack n S),T]).IsEquivalence) ∧
      (∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (fib[c₁,T].prod'
          fib[sliceToBase ((universalPrestableCurve.{0} n).over S),T]).IsEquivalence) ∧
      (∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (p ≫ b)).map f) ≫ (τ y).hom =
          (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
            ((sliceExtensionTotalComparison P.fullsubcategory).map f))) ∧
      (∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
        (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
          (MarkedCurveSections.familyOf (T := x.base)
            (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
      (∀ (x : (sliceExtension P.fullsubcategory).CoGrothendieck) (i : Fin n),
        yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
            (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
          yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
      ∀ (T : Scheme.{0}) (A : (sliceExtension P.fullsubcategory).obj ⟨op T⟩)
        (v : ∀ c : (sliceExtension ((universalPrestableCurve.{0} n).over S)).obj ⟨op T⟩,
          (fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj c) → (T ⟶ Y)),
        (∀ (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩)
          (a : A ≅ (inclFibre T g).obj ξ)
          (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩)
          (α : fib[p₀,⟨op (Over.mk g)⟩].obj ξ ≅
            fib[(universalPrestableCurve.{0} n).projectionOver S,⟨op (Over.mk g)⟩].obj c),
          v ((inclFibre T g).obj c) (fib[p,⟨op T⟩].mapIso a ≪≫ εp T g ξ ≪≫
              (inclFibre T g).mapIso α ≪≫ (εq T g c).symm) =
            yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
              ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom) ≫
              ξ.obj.of.obj.map ≫ pullback.fst sY g) →
        ∀ (c : (sliceExtension ((universalPrestableCurve.{0} n).over S)).obj ⟨op T⟩)
          (i : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj c),
          v c i = yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
              (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
                fib[b,⟨op T⟩].map i.inv)).left.hom ≫ (τ ⟨T, A⟩).hom) ≫
              A.1.fiber.obj.of.obj.map ≫ pullback.fst sY A.1.base.hom := by
  let D := (universalPrestableCurve.{0} n).data
  have hH : IsGroupoidValued (sliceExtension (prestableCurveStack n S)) :=
    sliceExtension_isGroupoid hBG
  -- The map of universal curves and the values of all maps on the objects of the slice.
  obtain ⟨c₁, ⟨hc⟩⟩ := exists_extension_of_sliceInclusion (V := D.curve)
    (fun U => D.isGroupoid U.unop) hiC (𝟙 ((universalPrestableCurve.{0} n).over S))
  obtain ⟨hB₀, εb, hεb, hεbn, -⟩ := exists_sliceExtension_value hiB b
    (𝟙 (prestableCurveStack n S)) ib
  obtain ⟨hC₀, εc, hεc, -, -⟩ := exists_sliceExtension_value hiC c₁
    (𝟙 ((universalPrestableCurve.{0} n).over S)) hc
  have hM₀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩) :
      fib[iM,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ :=
    congrArg (fun G => G.obj ξ) (hiM.choose (Over.mk g))
  obtain ⟨εp, hεp⟩ := exists_sliceExtension_map_value hH p₀ p ip hM₀ hB₀
  obtain ⟨εq, hεq⟩ := exists_sliceExtension_map_value hH
    ((universalPrestableCurve.{0} n).projectionOver S) q iq hC₀ hB₀
  obtain ⟨e, he⟩ := exists_restriction_cell_values (E := D.curve) (G := markedCurveStack n)
    D.projection S hiC q iq c₁ hc b ib hC₀ hB₀ εc hεc εb hεb
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := exists_familyCurve_total P p₀ mp hiM p ip b ib hM₀ hB₀
    εb hεb εp hεp
  refine ⟨hM₀, hB₀, hC₀, εp, εq, c₁, e, τ, hεp, hεq,
    sliceExtension_restriction_product (markedCurveStack n) S hiB b ⟨ib⟩,
    sliceExtension_restriction_product D.curve S hiC c₁ ⟨hc⟩, h1, h2, h3, fun T A v hv => ?_⟩
  exact targetValue_eq_of_slice P p₀ mp p q T (εp T) (εq T) b c₁ e (εb T) (hεbn T) (εc T)
    (fun g c => (he T g c).trans (congrArg (fun k => fib[b,⟨op T⟩].map k ≫ εb T g _)
      (hεq T g c).symm))
    (fun A => (τ ⟨T, A⟩).hom) (h4 T) (h5 T) A v hv

end HodgeAtoms.Stack
