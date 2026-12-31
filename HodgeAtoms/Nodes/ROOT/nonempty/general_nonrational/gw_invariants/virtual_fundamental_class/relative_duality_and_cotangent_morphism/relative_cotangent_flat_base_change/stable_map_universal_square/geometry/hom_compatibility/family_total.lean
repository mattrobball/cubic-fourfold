module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_total
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value

/-! # The curve of a family of marked maps, through the prestable curves over the base

The map from marked maps over schemes over `S` to marked curves over all schemes factors through
the prestable curves over `S`. The total space of its value at a marked map is the total space of
the curve of the marked map. -/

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

/-- Let `p₀` forget the map of a marked map with property `P`, let `p` be a map of slice extensions
which restricts to `p₀`, and let `b` send the prestable curves over `S` to marked curves over all
schemes. Let `εp` and `εb` be the values of `p` and `b` on the objects of the slice. The total space of the
value at a marked map of `p` followed by `b` is the curve of the marked map, naturally, over the
base and with the same markings. On the marked maps over a structure map it is given by `εp` and `εb`. -/
theorem exists_familyCurve_total {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
    {i : P.fullsubcategory ⟶ res[S,sliceExtension P.fullsubcategory]}
    (hi : IsSliceInclusion.{1, 0, 0, 1} P.fullsubcategory i)
    {j : prestableCurveStack n S ⟶ res[S,sliceExtension (prestableCurveStack n S)]}
    (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
    (κ : i ≫ res₁[S,p] ≅ p₀ ≫ j)
    (b : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
    (hb : j ≫ res₁[S,b] ≅ 𝟙 (prestableCurveStack n S))
    (hi₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      fib[i,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ)
    (hj₀ : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : (prestableCurveStack n S).obj ⟨op (Over.mk g)⟩),
      fib[j,⟨op (Over.mk g)⟩].obj A = (inclFibre T g).obj A)
    (εb : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : (prestableCurveStack n S).obj ⟨op (Over.mk g)⟩),
      fib[b,⟨op T⟩].obj ((inclFibre T g).obj A) ⟶ (A : (markedCurveStack.{0} n).obj ⟨op T⟩))
    (hεb : ∀ (T : Scheme.{0}) (g : T ⟶ S) (A : (prestableCurveStack n S).obj ⟨op (Over.mk g)⟩),
      εb T g A = fib[b,⟨op T⟩].map (eqToHom (hj₀ T g A).symm) ≫
        (hb.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app A)
    (εp : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      fib[p,⟨op T⟩].obj ((inclFibre T g).obj ξ) ≅
        (inclFibre T g).obj (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))
    (hεp : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      (εp T g ξ).hom = fib[p,⟨op T⟩].map (eqToHom (hi₀ T g ξ).symm) ≫
        (κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ ≫ eqToHom (hj₀ T g _)) :
    ∃ τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[p ≫ b,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total,
      (∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map (p ≫ b)).map f) ≫
            (τ y).hom =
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
      (∀ (T : Scheme.{0}) {x y : (sliceExtension P.fullsubcategory).obj ⟨op T⟩} (φ : x ⟶ y),
        (MarkedCurveSections.familyHom (T := T)
            (fib[b,⟨op T⟩].map (fib[p,⟨op T⟩].map φ))).left.hom ≫
              (τ ⟨T, y⟩).hom =
          (τ ⟨T, x⟩).hom ≫ yoneda.map (markedMapTotalCurveMap P φ.1)) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
        (τ ⟨T, (inclFibre T g).obj ξ⟩).hom =
          (MarkedCurveSections.familyHom (T := T)
            (fib[b,⟨op T⟩].map ((εp T g ξ).hom) ≫
              εb T g (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))).left.hom ≫
            (((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom).1.left.hom := by
  obtain ⟨e', he'⟩ := exists_restriction_comp_iso p₀ p κ b (𝟙 (prestableCurveStack n S)) hb
  obtain ⟨hi₁, ε, hε, hεn, hεr⟩ := exists_sliceExtension_value hi (p ≫ b) p₀ (e' ≪≫ ρ_ p₀)
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := exists_total_iso_of_sliceExtension_value P p₀ mp
    (p ≫ b) ε hεn hεr
  refine ⟨τ, h1, h2, h3, h4, fun T g ξ => (h5 T g ξ).trans ?_⟩
  refine congrArg (fun k => (MarkedCurveSections.familyHom (T := T) k).left.hom ≫ _) ?_
  -- The two descriptions of the value agree.
  have h6 : ((e' ≪≫ ρ_ p₀).hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ =
      fib[b,⟨op T⟩].map ((κ.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ) ≫
        (hb.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (fib[p₀,⟨op (Over.mk g)⟩].obj ξ) :=
    (Category.comp_id _).trans (he' T g ξ)
  have h7 : fib[p ≫ b,⟨op T⟩].map (eqToHom (hi₁ T g ξ).symm) =
      fib[b,⟨op T⟩].map (fib[p,⟨op T⟩].map (eqToHom (hi₀ T g ξ).symm)) := rfl
  have h8 : fib[b,⟨op T⟩].map (eqToHom (hj₀ T g (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))) ≫
      fib[b,⟨op T⟩].map (eqToHom (hj₀ T g (fib[p₀,⟨op (Over.mk g)⟩].obj ξ)).symm) = 𝟙 _ := by
    refine (fib[b,⟨op T⟩].map_comp _ _).symm.trans ?_
    rw [eqToHom_trans]
    exact CategoryTheory.Functor.map_id _ _
  have h9 := congrArg (· ≫ (hb.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app
    (fib[p₀,⟨op (Over.mk g)⟩].obj ξ)) h8
  rw [hε, h6, hεb, h7, hεp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans (h9.trans (Category.id_comp _))).symm

end HodgeAtoms.Stack
