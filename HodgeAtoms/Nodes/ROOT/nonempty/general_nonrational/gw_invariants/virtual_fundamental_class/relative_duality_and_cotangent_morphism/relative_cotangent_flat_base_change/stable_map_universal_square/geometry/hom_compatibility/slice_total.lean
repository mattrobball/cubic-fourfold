module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-! # The curve attached to a family of marked maps

Marked maps to `Y` over schemes over `S` form a stack over all schemes. The map which sends a marked
map to its curve takes values in the stack of marked curves. The total space of its value is the
total space of the curve of the marked map, naturally in all morphisms of marked maps. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)

/-- The identification of the curve of a marked map with the family attached to it is natural in
morphisms of marked maps. -/
private theorem familyHom_comp_forgetful_comparison
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
    {s : LocallyDiscrete (Over S)ᵒᵖ} {u u' : P.fullsubcategory.obj s} (α : u ⟶ u') :
    (MarkedCurveSections.familyHom (T := s.as.unop.left) (fib[p₀,s].map α)).left.hom ≫
        (((mp.hom.as.app s).toNatTrans.app u').hom.iso.hom).1.left.hom =
      (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom ≫
        yoneda.map α.hom.iso.hom.hom.curve.hom :=
  congrArg (fun φ => φ.hom.iso.hom.1.left.hom)
    ((mp.hom.as.app s).toNatTrans.naturality (ULift.up α))

set_option cleanup.letToHave false in
/-- Let `b` be a map from the stack of marked maps with property `P` to the stack of marked curves
whose values on marked maps are identified, naturally and compatibly with restriction, with those of
the forgetful map `p₀`. The total space of every value of `b` is the total space of the curve of the
marked map, naturally in all morphisms, over the base and with the same markings. -/
theorem exists_total_iso_of_sliceExtension_value
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
    (b : sliceExtension P.fullsubcategory ⟶ markedCurveStack n)
    (ε : ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      fib[b,⟨op T⟩].obj ((inclFibre T g).obj ξ) ⟶ fib[p₀,⟨op (Over.mk g)⟩].obj ξ)
    (hε : ∀ (T : Scheme.{0}) (g : T ⟶ S) {ξ ξ' : P.fullsubcategory.obj ⟨op (Over.mk g)⟩}
      (ψ : ξ ⟶ ξ'), fib[b,⟨op T⟩].map ((inclFibre T g).map ψ) ≫ ε T g ξ' =
        ε T g ξ ≫ fib[p₀,⟨op (Over.mk g)⟩].map ψ)
    (hεr : ∀ {T T' : Scheme.{0}} (g : T ⟶ S) (t : T' ⟶ T)
      (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      let f : Over.mk (t ≫ g) ⟶ Over.mk g := Over.homMk t rfl
      fib[b,⟨op T'⟩].map (isoP f ξ).hom ≫
          (b.naturality t.op.toLoc).hom.toNatTrans.app ((inclFibre T g).obj ξ) ≫
            ((markedCurveStack.{0} n).map t.op.toLoc).toFunctor.map (ε T g ξ) =
        ε T' (t ≫ g) ((P.fullsubcategory.map f.op.toLoc).toFunctor.obj ξ) ≫
          (p₀.naturality f.op.toLoc).hom.toNatTrans.app ξ) :
    ∃ τ : ∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
        (MarkedCurveSections.familyOf (T := x.base)
          (fib[b,⟨op x.base⟩].obj x.fiber)).space.left.obj ≅
          yoneda.obj x.fiber.1.fiber.obj.of.obj.curve.total,
      (∀ (x y : (sliceExtension P.fullsubcategory).CoGrothendieck) (f : x ⟶ y),
        markedCurveTotalMap ((Pseudofunctor.CoGrothendieck.map b).map f) ≫ (τ y).hom =
          (τ x).hom ≫ yoneda.map (markedMapTotalCurveMap P
            ((sliceExtensionTotalComparison P.fullsubcategory).map f))) ∧
      (∀ x : (sliceExtension P.fullsubcategory).CoGrothendieck,
        (τ x).hom ≫ yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.fiber.2) =
          (MarkedCurveSections.familyOf (T := x.base)
            (fib[b,⟨op x.base⟩].obj x.fiber)).space.hom.hom) ∧
      (∀ (x : (sliceExtension P.fullsubcategory).CoGrothendieck) (i : Fin n),
        yoneda.map (eqToHom x.fiber.2) ≫ ((MarkedCurveSections.familyOf (T := x.base)
            (fib[b,⟨op x.base⟩].obj x.fiber)).marking i).hom ≫ (τ x).hom =
          yoneda.map (x.fiber.1.fiber.obj.of.obj.curve.marking i)) ∧
      (∀ (T : Scheme.{0}) {x y : (sliceExtension P.fullsubcategory).obj ⟨op T⟩} (φ : x ⟶ y),
        (MarkedCurveSections.familyHom (T := T) (fib[b,⟨op T⟩].map φ)).left.hom ≫ (τ ⟨T, y⟩).hom =
          (τ ⟨T, x⟩).hom ≫ yoneda.map (markedMapTotalCurveMap P φ.1)) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
        (τ ⟨T, (inclFibre T g).obj ξ⟩).hom =
          (MarkedCurveSections.familyHom (T := T) (ε T g ξ)).left.hom ≫
            (((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom).1.left.hom := by
  let F := P.fullsubcategory
  let μ {s : LocallyDiscrete (Over S)ᵒᵖ} (u : F.obj s) :=
    (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom
  -- Every object over `T` is a marked map over some structure map `T ⟶ S`.
  have ex (T : Scheme.{0}) (x : (sliceExtension F).obj ⟨op T⟩) :
      ∃ (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩), x = (inclFibre T g).obj ξ :=
    ⟨SliceExtension.g (show (totalProj F).Fiber T from x), _,
      (SliceExtension.mk_eta (show (totalProj F).Fiber T from x)).symm⟩
  -- The identification at such a marked map.
  have t0 (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) :
      ∃ t : (MarkedCurveSections.familyOf (T := T)
          (fib[b,⟨op T⟩].obj ((inclFibre T g).obj ξ))).space.left.obj ≅
          yoneda.obj ξ.obj.of.obj.curve.total,
        t.hom = (MarkedCurveSections.familyHom (T := T) (ε T g ξ)).left.hom ≫ μ ξ ∧
        t.hom ≫ yoneda.map ξ.obj.of.obj.curve.toBase = (MarkedCurveSections.familyOf (T := T)
          (fib[b,⟨op T⟩].obj ((inclFibre T g).obj ξ))).space.hom.hom ∧
        ∀ i, ((MarkedCurveSections.familyOf (T := T)
          (fib[b,⟨op T⟩].obj ((inclFibre T g).obj ξ))).marking i).hom ≫ t.hom =
            yoneda.map (ξ.obj.of.obj.curve.marking i) := by
    obtain ⟨φ, hφ, hφb, hφm⟩ := exists_total_iso_of_familyHom (W := T) (ε T g ξ)
    obtain ⟨e, he, heb, hem⟩ := exists_total_iso_forgetful P p₀ mp ξ
    refine ⟨φ ≪≫ e.symm, ?_, ?_, fun i => ?_⟩
    · rw [Iso.trans_hom, Iso.symm_hom, hφ, he]
    · rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← heb, Iso.inv_hom_id_assoc]
      exact hφb
    · rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hφm]
      exact (Iso.comp_inv_eq e).2 (hem i).symm
  choose t ht htb htm using t0
  -- These identifications commute with the morphisms over a fixed scheme.
  have nat {T : Scheme.{0}} {g g' : T ⟶ S} (ξ : F.obj ⟨op (Over.mk g)⟩)
      (ξ' : F.obj ⟨op (Over.mk g')⟩) (φ : (inclFibre T g).obj ξ ⟶ (inclFibre T g').obj ξ') :
      (t T g ξ).hom ≫ yoneda.map (markedMapTotalCurveMap P φ.1) =
        (MarkedCurveSections.familyHom (T := T)
          (fib[b,⟨op T⟩].map φ ≫ ε T g' ξ')).left.hom ≫ μ ξ' := by
    obtain rfl : g = g' := SliceExtension.g_eq_of_hom φ
    obtain ⟨ψ, rfl⟩ := (inclFibre (F := F) T g).map_surjective φ
    have h1 : markedMapTotalCurveMap P ((inclFibre T g).map ψ).1 =
        ψ.hom.iso.hom.hom.curve.hom := markedMapTotalCurveMap_ι P ψ
    rw [h1, ht, hε, familyHom_comp_left_hom, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (familyHom_comp_forgetful_comparison P p₀ mp ψ).symm
  have comp (T : Scheme.{0}) (x : (sliceExtension F).obj ⟨op T⟩) :
      ∃ k : (MarkedCurveSections.familyOf (T := T) (fib[b,⟨op T⟩].obj x)).space.left.obj ≅
          yoneda.obj x.1.fiber.obj.of.obj.curve.total,
        (∀ (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) (φ : x ⟶ (inclFibre T g).obj ξ),
          k.hom ≫ yoneda.map (markedMapTotalCurveMap P φ.1) =
            (MarkedCurveSections.familyHom (T := T)
              (fib[b,⟨op T⟩].map φ ≫ ε T g ξ)).left.hom ≫ μ ξ) ∧
        k.hom ≫ yoneda.map (x.1.fiber.obj.of.obj.curve.toBase ≫ eqToHom x.2) =
          (MarkedCurveSections.familyOf (T := T) (fib[b,⟨op T⟩].obj x)).space.hom.hom ∧
        ∀ i, yoneda.map (eqToHom x.2) ≫ ((MarkedCurveSections.familyOf (T := T)
          (fib[b,⟨op T⟩].obj x)).marking i).hom ≫ k.hom =
            yoneda.map (x.1.fiber.obj.of.obj.curve.marking i) := by
    obtain ⟨g, ξ, rfl⟩ := ex T x
    refine ⟨t T g ξ, fun g' ξ' φ => nat ξ ξ' φ, ?_, fun i => ?_⟩
    · refine Eq.trans ?_ (htb T g ξ)
      exact congrArg (fun m => (t T g ξ).hom ≫ yoneda.map m) (Category.comp_id _)
    · refine (congrArg (· ≫ _) (yoneda.map_id T)).trans ((Category.id_comp _).trans ?_)
      exact htm T g ξ i
  choose k hk hkb hkm using comp
  have hkt (T : Scheme.{0}) (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩) :
      (k T ((inclFibre T g).obj ξ)).hom =
        (MarkedCurveSections.familyHom (T := T) (ε T g ξ)).left.hom ≫ μ ξ := by
    have h := hk T _ g ξ (𝟙 _)
    have h1 : markedMapTotalCurveMap P (𝟙 ((inclFibre T g).obj ξ) :
        (inclFibre T g).obj ξ ⟶ (inclFibre T g).obj ξ).1 = 𝟙 _ := markedMapTotalCurveMap_id P _
    rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact (Category.comp_id _).symm.trans h
  have hkv (T : Scheme.{0}) {x y : (sliceExtension F).obj ⟨op T⟩} (φ : x ⟶ y) :
      (MarkedCurveSections.familyHom (T := T) (fib[b,⟨op T⟩].map φ)).left.hom ≫ (k T y).hom =
        (k T x).hom ≫ yoneda.map (markedMapTotalCurveMap P φ.1) := by
    obtain ⟨g, ξ, rfl⟩ := ex T y
    rw [hk T x g ξ φ, hkt, familyHom_comp_left_hom, Category.assoc]
  refine ⟨fun x => k x.base x.fiber, ?_, fun x => hkb x.base x.fiber,
    fun x i => hkm x.base x.fiber i, hkv, hkt⟩
  rintro ⟨T', x⟩ ⟨T, y⟩ ⟨r, φ₀⟩
  obtain ⟨g, ξ, rfl⟩ := ex T y
  change T' ⟶ T at r
  let f : Over.mk (r ≫ g) ⟶ Over.mk g := Over.homMk r rfl
  let ξ' := (F.map f.op.toLoc).toFunctor.obj ξ
  let φ : x ⟶ (inclFibre T' (r ≫ g)).obj ξ' := φ₀ ≫ (isoP f ξ).inv
  have hφ : φ ≫ (isoP f ξ).hom = φ₀ :=
    (Category.assoc _ _ _).trans ((congrArg (φ₀ ≫ ·) (isoP f ξ).inv_hom_id).trans
      (Category.comp_id _))
  -- The map of total curves.
  have h1 : markedMapTotalCurveMap P ((sliceExtensionTotalComparison F).map
        (Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨T', x⟩)
          (Y := ⟨T, (inclFibre T g).obj ξ⟩) r φ₀)) =
      markedMapTotalCurveMap P φ.1 ≫ pullback.fst ξ.obj.of.obj.curve.toBase r := by
    have h2 : (sliceExtensionTotalComparison F).map
        (Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨T', x⟩)
          (Y := ⟨T, (inclFibre T g).obj ξ⟩) r φ₀) =
        φ.1 ≫ Pseudofunctor.CoGrothendieck.cartesianLift ξ f := by
      rw [← isoP_hom_fac f ξ, ← Category.assoc]
      exact congrArg (· ≫ _) (congrArg Subtype.val hφ).symm
    rw [h2]
    exact (markedMapTotalCurveMap_comp P φ.1 _).trans
      (congrArg (markedMapTotalCurveMap P φ.1 ≫ ·) (markedMapTotalCurveMap_cartesianLift P f ξ))
  -- The comparison of the two restrictions.
  have h3 : fib[b,⟨op T'⟩].map φ ≫ ε T' (r ≫ g) ξ' ≫
        (p₀.naturality f.op.toLoc).hom.toNatTrans.app ξ =
      (fib[b,⟨op T'⟩].map φ₀ ≫
        (b.naturality r.op.toLoc).hom.toNatTrans.app ((inclFibre T g).obj ξ)) ≫
          ((markedCurveStack.{0} n).map r.op.toLoc).toFunctor.map (ε T g ξ) := by
    refine (congrArg (_ ≫ ·) (hεr g r ξ).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((fib[b,⟨op T'⟩].map_comp _ _).symm.trans
      (congrArg fib[b,⟨op T'⟩].map hφ))).trans ?_
    exact (Category.assoc _ _ _).symm
  have h0 := markedCurveTotalMap_def ((Pseudofunctor.CoGrothendieck.map b).map
    (Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨T', x⟩) (Y := ⟨T, (inclFibre T g).obj ξ⟩) r φ₀))
  refine (congrArg (· ≫ (k T ((inclFibre T g).obj ξ)).hom) h0).trans ?_
  refine Eq.trans ?_ (congrArg (fun m => (k T' x).hom ≫ yoneda.map m) h1).symm
  refine (congrArg (_ ≫ ·) (hkt T g ξ)).trans ?_
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (yoneda.map_comp _ _).symm).trans rfl)
  refine Eq.trans ?_ ((congrArg (· ≫ _) (hk T' x (r ≫ g) ξ' φ).symm).trans (Category.assoc _ _ _))
  have h4 : μ ξ' ≫ yoneda.map (pullback.fst ξ.obj.of.obj.curve.toBase r) =
      (MarkedCurveSections.familyHom (T := T')
        ((p₀.naturality f.op.toLoc).hom.toNatTrans.app ξ)).left.hom ≫
        pullback.fst (MarkedCurveSections.familyOf (T := T)
          (fib[p₀,⟨op (Over.mk g)⟩].obj ξ)).space.hom.hom (yoneda.map r) ≫ μ ξ :=
    forgetful_comparison_pull P p₀ mp f.op.toLoc ξ
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h4).symm
  have h5 := (congrArg (fun m => (MarkedCurveSections.familyHom (T := T') m).left.hom)
    ((Category.assoc _ _ _).trans h3))
  have h6 := (familyHom_comp_left_hom (T := T') (fib[b,⟨op T'⟩].map φ ≫ ε T' (r ≫ g) ξ')
    ((p₀.naturality f.op.toLoc).hom.toNatTrans.app ξ)).symm.trans
      (h5.trans (familyHom_comp_left_hom (T := T') _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) h6).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ μ ξ)
    (familyHom_restrict_fst n r (ε T g ξ)).symm).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack
