module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphismOn
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

/-! # Values of a target map at arbitrary points

A target map on the universal curve is given by its values at the points whose marked map and whose
point of the universal curve lie over the same structure map. Its value at every point is given by
the same rule, read in the stack of marked curves over all schemes. -/

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Let `A` be a marked map over `T`, and let `v` give a map `T ⟶ Y` for every point `c` of the
universal curve and every identification of its curve with that of `A`. If `v` is the value of the
marked map at the point whenever both lie over the same structure map, then `v` is always given by
this rule: the section of `c`, carried to the curve of `A`, followed by the marked map. -/
theorem targetValue_eq_of_slice {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
    (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      sliceExtension (prestableCurveStack n S)) (T : Scheme.{0})
    (εp : ∀ (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      fib[p,⟨op T⟩].obj ((inclFibre T g).obj ξ) ≅
        (inclFibre T g).obj (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))
    (εq : ∀ (g : T ⟶ S) (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩),
      fib[q,⟨op T⟩].obj ((inclFibre T g).obj c) ≅ (inclFibre T g).obj
        (fib[(universalPrestableCurve.{0} n).projectionOver S,⟨op (Over.mk g)⟩].obj c))
    (b : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
    (c₁ : sliceExtension ((universalPrestableCurve.{0} n).over S) ⟶
      (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ b ≅ c₁ ≫ (universalPrestableCurve.{0} n).data.projection)
    (εb : ∀ (g : T ⟶ S) (A : (prestableCurveStack n S).obj ⟨op (Over.mk g)⟩),
      fib[b,⟨op T⟩].obj ((inclFibre T g).obj A) ⟶ (A : (markedCurveStack.{0} n).obj ⟨op T⟩))
    (hεb : ∀ (g : T ⟶ S) {A A' : (prestableCurveStack n S).obj ⟨op (Over.mk g)⟩}
      (φ : A ⟶ A'), fib[b,⟨op T⟩].map ((inclFibre T g).map φ) ≫ εb g A' = εb g A ≫ φ)
    (εc : ∀ (g : T ⟶ S) (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩),
      fib[c₁,⟨op T⟩].obj ((inclFibre T g).obj c) ⟶
        (c : (universalPrestableCurve.{0} n).data.curve.obj ⟨op T⟩))
    (he : ∀ (g : T ⟶ S) (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩),
      (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c) ≫
          fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map (εc g c) =
        fib[b,⟨op T⟩].map (εq g c).hom ≫ εb g
            (fib[(universalPrestableCurve.{0} n).projectionOver S,⟨op (Over.mk g)⟩].obj c))
    (τ : ∀ A : (sliceExtension P.fullsubcategory).obj ⟨op T⟩,
      (MarkedCurveSections.familyOf (T := T)
        (fib[b,⟨op T⟩].obj (fib[p,⟨op T⟩].obj A))).space.left.obj ⟶
        yoneda.obj A.1.fiber.obj.of.obj.curve.total)
    (hτ : ∀ {A A' : (sliceExtension P.fullsubcategory).obj ⟨op T⟩} (φ : A ⟶ A'),
      (MarkedCurveSections.familyHom (T := T)
          (fib[b,⟨op T⟩].map (fib[p,⟨op T⟩].map φ))).left.hom ≫ τ A' =
        τ A ≫ yoneda.map (markedMapTotalCurveMap P φ.1))
    (hτi : ∀ (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩),
      τ ((inclFibre T g).obj ξ) =
        (MarkedCurveSections.familyHom (T := T) (fib[b,⟨op T⟩].map (εp g ξ).hom ≫
            εb g (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))).left.hom ≫
          ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom)
    (A : (sliceExtension P.fullsubcategory).obj ⟨op T⟩)
    (v : ∀ c : (sliceExtension ((universalPrestableCurve.{0} n).over S)).obj ⟨op T⟩,
      (fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj c) → (T ⟶ Y))
    (hv : ∀ (g : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩)
      (a : A ≅ (inclFibre T g).obj ξ)
      (c : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩)
      (α : fib[p₀,⟨op (Over.mk g)⟩].obj ξ ≅
        fib[(universalPrestableCurve.{0} n).projectionOver S,⟨op (Over.mk g)⟩].obj c),
      v ((inclFibre T g).obj c) (fib[p,⟨op T⟩].mapIso a ≪≫ εp g ξ ≪≫
          (inclFibre T g).mapIso α ≪≫ (εq g c).symm) =
        yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
          ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom) ≫
          ξ.obj.of.obj.map ≫ pullback.fst sY g)
    (c : (sliceExtension ((universalPrestableCurve.{0} n).over S)).obj ⟨op T⟩)
    (i : fib[p,⟨op T⟩].obj A ≅ fib[q,⟨op T⟩].obj c) :
    v c i = yoneda.preimage ((fib[c₁,⟨op T⟩].obj c).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := T) ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
          fib[b,⟨op T⟩].map i.inv)).left.hom ≫ τ A) ≫
        A.1.fiber.obj.of.obj.map ≫ pullback.fst sY A.1.base.hom := by
  let π := (universalPrestableCurve.{0} n).data.projection
  -- Write the two points over a structure map of `T`.
  obtain ⟨g, cc, rfl⟩ : ∃ (g : T ⟶ S)
      (cc : ((universalPrestableCurve.{0} n).over S).obj ⟨op (Over.mk g)⟩),
      c = (inclFibre T g).obj cc :=
    ⟨SliceExtension.g (show (totalProj _).Fiber T from c), _,
      (SliceExtension.mk_eta (show (totalProj _).Fiber T from c)).symm⟩
  obtain ⟨g', ξ, hA⟩ : ∃ (g' : T ⟶ S) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g')⟩),
      A = (inclFibre T g').obj ξ :=
    ⟨SliceExtension.g (show (totalProj _).Fiber T from A), _,
      (SliceExtension.mk_eta (show (totalProj _).Fiber T from A)).symm⟩
  let ε₀ : A ≅ (inclFibre T g').obj ξ := eqToIso hA
  let i' : (inclFibre T g').obj (fib[p₀,⟨op (Over.mk g')⟩].obj ξ) ≅ (inclFibre T g).obj
      (fib[(universalPrestableCurve.{0} n).projectionOver S,⟨op (Over.mk g)⟩].obj cc) :=
    (εp g' ξ).symm ≪≫ fib[p,⟨op T⟩].mapIso ε₀.symm ≪≫ i ≪≫ εq g cc
  obtain rfl : g' = g := SliceExtension.g_eq_of_hom i'.hom
  let α := (inclFibre T g').preimageIso i'
  have hα : (inclFibre T g').mapIso α = i' :=
    Iso.ext ((inclFibre T g').map_preimage i'.hom)
  have hε : fib[p,⟨op T⟩].map ε₀.hom ≫ fib[p,⟨op T⟩].map ε₀.inv = 𝟙 _ :=
    (fib[p,⟨op T⟩].map_comp _ _).symm.trans
      ((congrArg fib[p,⟨op T⟩].map ε₀.hom_inv_id).trans (CategoryTheory.Functor.map_id _ _))
  have hi : fib[p,⟨op T⟩].mapIso ε₀ ≪≫ εp g' ξ ≪≫ (inclFibre T g').mapIso α ≪≫
      (εq g' cc).symm = i := by
    rw [hα]
    apply Iso.ext
    simp only [i', Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i.hom) hε).trans (Category.id_comp _))
  refine (congrArg (v _) hi.symm).trans ((hv g' ξ ε₀ cc α).trans ?_)
  -- The map of curves from the family `A` to `ξ` preserves the maps to `Y`.
  let t := markedMapTotalCurveMap P ε₀.hom.1
  have ht : t ≫ ξ.obj.of.obj.map ≫ pullback.fst sY g' =
      A.1.fiber.obj.of.obj.map ≫ pullback.fst sY A.1.base.hom :=
    (markedMapTotalCurveMap_comm P ε₀.hom.1).2.2
  refine Eq.trans ?_ (congrArg (_ ≫ ·) ht)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ (ξ.obj.of.obj.map ≫ pullback.fst sY g')) ?_
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
  -- The comparison of the two families of curves.
  have h1 : fib[π,⟨op T⟩].map (εc g' cc) ≫ α.inv =
      (((e.inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g').obj cc) ≫ fib[b,⟨op T⟩].map i.inv) ≫
        fib[b,⟨op T⟩].map (fib[p,⟨op T⟩].map ε₀.hom)) ≫
        fib[b,⟨op T⟩].map (εp g' ξ).hom ≫ εb g' (fib[p₀,⟨op (Over.mk g')⟩].obj ξ) := by
    have h3 : (e.inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g').obj cc) ≫
        (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g').obj cc) = 𝟙 _ :=
      congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g').obj cc)) e.inv_hom_id
    have h2 : fib[π,⟨op T⟩].map (εc g' cc) =
        (e.inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g').obj cc) ≫
          fib[b,⟨op T⟩].map (εq g' cc).hom ≫ εb g' (fib[(universalPrestableCurve.{0}
            n).projectionOver S,⟨op (Over.mk g')⟩].obj cc) := by
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (he g' cc))
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact ((congrArg (· ≫ _) h3).trans (Category.id_comp _)).symm
    have h4 : (inclFibre T g').map α.inv = (εq g' cc).inv ≫
        i.inv ≫ fib[p,⟨op T⟩].map ε₀.hom ≫ (εp g' ξ).hom := by
      refine (congrArg Iso.inv hα).trans ?_
      simp only [i', Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc]
    have h5 := (hεb g' α.inv).symm
    have h6 : fib[b,⟨op T⟩].map (εq g' cc).hom ≫ fib[b,⟨op T⟩].map (εq g' cc).inv = 𝟙 _ :=
      (fib[b,⟨op T⟩].map_comp _ _).symm.trans
        ((congrArg fib[b,⟨op T⟩].map (εq g' cc).hom_inv_id).trans
          (CategoryTheory.Functor.map_id _ _))
    rw [h2]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h5))).trans ?_
    rw [h4]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) h6).trans (Category.id_comp _)
  -- The section of the point of the universal curve.
  have hs : cc.val.section_.hom =
      (fib[c₁,⟨op T⟩].obj ((inclFibre T g').obj cc)).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := T) (fib[π,⟨op T⟩].map (εc g' cc))).left.hom :=
    congrArg (fun s => s.section_.hom) (εc g' cc).map_val.symm
  refine (congrArg (· ≫ _) hs).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hτ ε₀.hom))
  rw [hτi]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (familyHom_comp_left_hom (T := T) _ α.inv).symm).trans ?_
  refine (congrArg (fun k => (MarkedCurveSections.familyHom (T := T) k).left.hom ≫ _) h1).trans ?_
  refine (congrArg (· ≫ _) (familyHom_comp_left_hom (T := T) _ _)).trans ?_
  refine (congrArg (fun k => (k ≫ _) ≫ _) (familyHom_comp_left_hom (T := T) _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end HodgeAtoms.Stack
