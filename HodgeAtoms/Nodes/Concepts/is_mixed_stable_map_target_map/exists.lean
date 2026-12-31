module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_comp_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.cat_strongTrans_nat_id_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.family_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map


public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Every family `Φ` of stable maps to `Y` over `B` has a target map: a map from its universal curve to
`Y` whose value at a point made of a stable map `ξ`, a point `t` of the universal curve and an
identification of the two curves is the value of `ξ` at `t`. -/
theorem exists_isMixedStableMapTargetMap {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj] {M : SchPseudofunctor.{0}}
    (Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n) :
    ∃ F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).StrongTrans
      (schemeStack Y.left).toSchPseudofunctor, IsMixedStableMapTargetMap Y n Φ p₀ mp F := by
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
  have hH : IsGroupoidValued (sliceExtension (prestableCurveStack n B)) :=
    sliceExtension_isGroupoid hG
  obtain ⟨c₁, ⟨hc⟩⟩ := exists_extension_of_sliceInclusion
    (V := (universalPrestableCurve.{0} n).data.curve)
    (fun U => (universalPrestableCurve.{0} n).data.isGroupoid U.unop) hiC
    (𝟙 ((universalPrestableCurve.{0} n).over B))
  obtain ⟨hB₀, εb, hεbE, hεbN, -⟩ := exists_sliceExtension_value hiB b
    (𝟙 (prestableCurveStack n B)) ib
  obtain ⟨hC₀, εc, hεcE, -, -⟩ := exists_sliceExtension_value hiC c₁
    (𝟙 ((universalPrestableCurve.{0} n).over B)) hc
  have hM₀ (T : Scheme.{0}) (g : T ⟶ B) (ξ : P.fullsubcategory.obj ⟨op (Over.mk g)⟩) :
      fib[iM,⟨op (Over.mk g)⟩].obj ξ = (inclFibre T g).obj ξ :=
    congrArg (fun G => G.obj ξ) (hiM.choose (Over.mk g))
  obtain ⟨εp, hεp⟩ := exists_sliceExtension_map_value hH p₀ (sliceExtensionMap p₀) ip hM₀ hB₀
  obtain ⟨εq, hεq⟩ := exists_sliceExtension_map_value hH q₀ (sliceExtensionMap q₀) iq hC₀ hB₀
  obtain ⟨e, he⟩ := exists_restriction_cell_values
    (universalPrestableCurve.{0} n).data.projection B hiC (sliceExtensionMap q₀) iq c₁ hc b ib
    hC₀ hB₀ εc hεcE εb hεbE
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := exists_familyCurve_total P p₀ mp hiM (sliceExtensionMap p₀)
    ip b ib hM₀ hB₀ εb hεbE εp hεp
  have hp : ∀ (T : Scheme.{0}) (g : T ⟶ B)
      (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩),
      εp T g ξ = eqToIso (sliceMap_obj_inclFibre_eq p₀ T g ξ) :=
    fun T g ξ => Iso.ext ((hεp T g ξ).trans (hip T g ξ))
  have hq : ∀ (T : Scheme.{0}) (g : T ⟶ B)
      (c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩),
      εq T g c = eqToIso (sliceMap_obj_inclFibre_eq q₀ T g c) :=
    fun T g c => Iso.ext ((hεq T g c).trans (hiq T g c))
  -- The value of the target map at a point, by the formula of `exists_mixedTarget_values`.
  let pt : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ),
      (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).obj V → (V.as.unop ⟶ Y.left) :=
    fun V x =>
      yoneda.preimage ((fib[c₁,V].obj x.snd).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := V.as.unop)
          ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom) ≫
        (fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
          pullback.fst Y.hom (fib[Φ,V].obj x.fst).1.base.hom
  have hpt : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).obj V),
      pt V x = yoneda.preimage ((fib[c₁,V].obj x.snd).val.section_.hom ≫
        (MarkedCurveSections.familyHom (T := V.as.unop)
          ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom) ≫
        (fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
          pullback.fst Y.hom (fib[Φ,V].obj x.fst).1.base.hom :=
    fun V x => rfl
  have hptY : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).obj V),
      yoneda.map (pt V x) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj x.fst).1.base.hom) := by
    intro V x
    show yoneda.map (yoneda.preimage _ ≫ _ ≫ _) = _
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, ← yoneda.map_comp]
    simp only [Category.assoc]
  have map_eq : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {x y : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).obj V}, (x ⟶ y) → pt V x = pt V y := by
    intro V x y θ
    let φ := fib[Φ,V].map θ.fst
    have hw : fib[sliceExtensionMap p₀,V].map φ ≫ y.iso.hom =
        x.iso.hom ≫ fib[sliceExtensionMap q₀,V].map θ.snd := θ.w
    have hθ0 : x.iso.inv ≫ fib[sliceExtensionMap p₀,V].map φ =
        fib[sliceExtensionMap q₀,V].map θ.snd ≫ y.iso.inv := by
      apply (cancel_epi x.iso.hom).mp
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      apply (cancel_mono y.iso.hom).mp
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hw
    have hθ : fib[b,V].map x.iso.inv ≫ fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ) =
        fib[b,V].map (fib[sliceExtensionMap q₀,V].map θ.snd) ≫ fib[b,V].map y.iso.inv := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hθ0]
    have he_nat : (e.inv.as.app V).toNatTrans.app x.snd ≫
          fib[b,V].map (fib[sliceExtensionMap q₀,V].map θ.snd) =
        fib[(universalPrestableCurve.{0} n).data.projection,V].map (fib[c₁,V].map θ.snd) ≫
          (e.inv.as.app V).toNatTrans.app y.snd :=
      ((e.inv.as.app V).toNatTrans.naturality θ.snd).symm
    have hfam : ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv) ≫
          fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ) =
        fib[(universalPrestableCurve.{0} n).data.projection,V].map (fib[c₁,V].map θ.snd) ≫
          ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv) := by
      rw [Category.assoc, hθ, ← Category.assoc, he_nat, Category.assoc]
    have hs' : (fib[c₁,V].obj y.snd).val.section_.hom =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom :=
      congrArg (fun s => s.section_.hom) (fib[c₁,V].map θ.snd).map_val.symm
    have hτφ : (MarkedCurveSections.familyHom (T := V.as.unop)
          (fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom =
        (τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom ≫
          yoneda.map (markedMapTotalCurveMap P φ.1) :=
      h4 V.as.unop φ
    have htφ : markedMapTotalCurveMap P φ.1 ≫
          (fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
          pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom =
        (fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
          pullback.fst Y.hom (fib[Φ,V].obj x.fst).1.base.hom :=
      (markedMapTotalCurveMap_comm P φ.1).2.2
    apply yoneda.map_injective
    rw [hptY, hptY]
    have s1 : (fib[c₁,V].obj y.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        ((fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom) ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      congrArg (· ≫ _) hs'
    have s2 : ((fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom) ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      Category.assoc _ _ _
    have s3 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          ((MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom) ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
    have s4 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          ((MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd))).left.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv)).left.hom) ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd) ≫
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      congrArg (fun k => _ ≫ k ≫ _ ≫ _) (familyHom_comp_left_hom (T := V.as.unop) _ _).symm
    have s5 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[(universalPrestableCurve.{0} n).data.projection,V].map
              (fib[c₁,V].map θ.snd) ≫
            ((e.inv.as.app V).toNatTrans.app y.snd ≫ fib[b,V].map y.iso.inv))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv) ≫
              fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      congrArg (fun k => _ ≫ (MarkedCurveSections.familyHom (T := V.as.unop) k).left.hom ≫ _ ≫ _)
        hfam.symm
    have s6 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv) ≫
              fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          ((MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom) ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      congrArg (fun k => _ ≫ k ≫ _ ≫ _) (familyHom_comp_left_hom (T := V.as.unop) _ _)
    have s7 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          ((MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom) ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          ((MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom) ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
        (congrArg (fun k => _ ≫ _ ≫ k) (Category.assoc _ _ _).symm)
    have s8 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          ((MarkedCurveSections.familyHom (T := V.as.unop)
            (fib[b,V].map (fib[sliceExtensionMap p₀,V].map φ))).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj y.fst⟩).hom) ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          ((τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom ≫
            yoneda.map (markedMapTotalCurveMap P φ.1)) ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) :=
      congrArg (fun k => _ ≫ _ ≫ k ≫ _) hτφ
    have s9 : (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          ((τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom ≫
            yoneda.map (markedMapTotalCurveMap P φ.1)) ≫
          yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
        (fib[c₁,V].obj x.snd).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := V.as.unop)
            ((e.inv.as.app V).toNatTrans.app x.snd ≫ fib[b,V].map x.iso.inv)).left.hom ≫
          (τ ⟨V.as.unop, fib[Φ,V].obj x.fst⟩).hom ≫
          yoneda.map ((fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj x.fst).1.base.hom) := by
      have h2 : yoneda.map (markedMapTotalCurveMap P φ.1) ≫
            yoneda.map ((fib[Φ,V].obj y.fst).1.fiber.obj.of.obj.map ≫
              pullback.fst Y.hom (fib[Φ,V].obj y.fst).1.base.hom) =
          yoneda.map ((fib[Φ,V].obj x.fst).1.fiber.obj.of.obj.map ≫
            pullback.fst Y.hom (fib[Φ,V].obj x.fst).1.base.hom) := by
        rw [← yoneda.map_comp, htφ]
      rw [Category.assoc, h2]
    exact (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans
      (s6.trans (s7.trans (s8.trans s9)))))))).symm
  have pull_eq : ∀ {V W : LocallyDiscrete Scheme.{0}ᵒᵖ} (v : V ⟶ W)
      (x : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).obj V),
      pt W (((TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).map v).toFunctor.obj x) = v.as.unop ≫ pt V x := by
    intro V W v x
    apply yoneda.map_injective
    rw [yoneda.map_comp (v.as.unop) (pt V x), hptY, hptY]
    exact curvePoint_value_pullback P Φ (sliceExtensionMap p₀) (sliceExtensionMap q₀) b c₁ e τ h1
      v x _ rfl
  have slice_comp : ∀ (T : Scheme.{0}) (g : T ⟶ B)
      (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩)
      (m : M.obj ⟨op T⟩)
      (e0 : (Φ.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ)
      (c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩)
      (α : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
        (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c),
      let i : ((Φ ≫ sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.obj m ≅
          ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c) :=
        ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e0 ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
          (inclFibre T g).mapIso α ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm
      let σ : T ⟶ ξ.obj.of.obj.curve.total :=
        yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
          ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom)
      pt ⟨op T⟩ ⟨m, (inclFibre T g).obj c, i⟩ =
        σ ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.hom g := by
    intro T g ξ m e0 c α i σ
    have hi_def : i = ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e0 ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
        (inclFibre T g).mapIso α ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm := rfl
    have hσ_def : σ = yoneda.preimage (c.val.section_.hom ≫
        (MarkedCurveSections.familyHom α.inv).left.hom ≫
        ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom) := rfl
    have hi : fib[sliceExtensionMap p₀,⟨op T⟩].mapIso e0 ≪≫ εp T g ξ ≪≫
        (inclFibre T g).mapIso α ≪≫ (εq T g c).symm = i := by
      rw [hp T g ξ, hq T g c]
      exact hi_def.symm
    have hτi : (τ ⟨T, (inclFibre T g).obj ξ⟩).hom =
        (MarkedCurveSections.familyHom (T := T)
          (fib[b,⟨op T⟩].map (εp T g ξ).hom ≫
            εb T g (fib[p₀,⟨op (Over.mk g)⟩].obj ξ))).left.hom ≫
        ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom :=
      h5 T g ξ
    have hτ : (MarkedCurveSections.familyHom (T := T)
          (fib[b,⟨op T⟩].map (fib[sliceExtensionMap p₀,⟨op T⟩].map e0.hom))).left.hom ≫
          (τ ⟨T, (inclFibre T g).obj ξ⟩).hom =
        (τ ⟨T, fib[Φ,⟨op T⟩].obj m⟩).hom ≫
          yoneda.map (markedMapTotalCurveMap P e0.hom.1) :=
      h4 T e0.hom
    have ht : markedMapTotalCurveMap P e0.hom.1 ≫ ξ.obj.of.obj.map ≫
        pullback.fst Y.hom g =
        (fib[Φ,⟨op T⟩].obj m).1.fiber.obj.of.obj.map ≫
          pullback.fst Y.hom (fib[Φ,⟨op T⟩].obj m).1.base.hom :=
      (markedMapTotalCurveMap_comm P e0.hom.1).2.2
    have hs : c.val.section_.hom =
        (fib[c₁,⟨op T⟩].obj ((inclFibre T g).obj c)).val.section_.hom ≫
          (MarkedCurveSections.familyHom (T := T)
            (fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map
              (εc T g c))).left.hom :=
      congrArg (fun s => s.section_.hom) (εc T g c).map_val.symm
    have he' : (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c) ≫
          fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map (εc T g c) =
        fib[b,⟨op T⟩].map (εq T g c).hom ≫ εb T g (fib[q₀,⟨op (Over.mk g)⟩].obj c) :=
      (he T g c).trans (congrArg (fun k => fib[b,⟨op T⟩].map k ≫ εb T g _)
        (hεq T g c).symm)
    have h1 : fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map (εc T g c) ≫
          α.inv =
        (((e.inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c) ≫
          fib[b,⟨op T⟩].map i.inv) ≫
          fib[b,⟨op T⟩].map (fib[sliceExtensionMap p₀,⟨op T⟩].map e0.hom)) ≫
          fib[b,⟨op T⟩].map (εp T g ξ).hom ≫ εb T g (fib[p₀,⟨op (Over.mk g)⟩].obj ξ) := by
      have h3 : (e.inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c) ≫
            (e.hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c) = 𝟙 _ :=
        congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c))
          e.inv_hom_id
      have h2 : fib[(universalPrestableCurve.{0} n).data.projection,⟨op T⟩].map (εc T g c) =
          (e.inv.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj c) ≫
            fib[b,⟨op T⟩].map (εq T g c).hom ≫ εb T g (fib[q₀,⟨op (Over.mk g)⟩].obj c) := by
        refine Eq.trans ?_ (congrArg (_ ≫ ·) he')
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact ((congrArg (· ≫ _) h3).trans (Category.id_comp _)).symm
      have h4iso : (inclFibre T g).map α.inv = (εq T g c).inv ≫ i.inv ≫
            fib[sliceExtensionMap p₀,⟨op T⟩].map e0.hom ≫ (εp T g ξ).hom := by
        have h := congrArg Iso.inv hi
        simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv] at h
        rw [← h]
        simp only [Category.assoc, Iso.inv_hom_id_assoc,
          Iso.inv_hom_id, Iso.hom_inv_id, Category.comp_id, Category.id_comp,
          ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_id]
      have h5b := (hεbN T g α.inv).symm
      have h6 : fib[b,⟨op T⟩].map (εq T g c).hom ≫ fib[b,⟨op T⟩].map (εq T g c).inv = 𝟙 _ :=
        (fib[b,⟨op T⟩].map_comp _ _).symm.trans
          ((congrArg fib[b,⟨op T⟩].map (εq T g c).hom_inv_id).trans
            (CategoryTheory.Functor.map_id _ _))
      rw [h2]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h5b))).trans ?_
      rw [h4iso]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ _) h6).trans (Category.id_comp _)
    rw [hpt]
    refine Eq.symm ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ht)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (ξ.obj.of.obj.map ≫ pullback.fst Y.hom g)) ?_
    apply yoneda.map_injective
    rw [hσ_def, yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
    refine (congrArg (· ≫ _) hs).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hτ)
    rw [hτi]
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (familyHom_comp_left_hom (T := T) _ α.inv).symm).trans ?_
    refine (congrArg (fun k => (MarkedCurveSections.familyHom (T := T) k).left.hom ≫ _)
      h1).trans ?_
    refine (congrArg (· ≫ _) (familyHom_comp_left_hom (T := T) _ _)).trans ?_
    refine (congrArg (fun k => (k ≫ _) ≫ _) (familyHom_comp_left_hom (T := T) _ _)).trans ?_
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  let F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap q₀)).StrongTrans (schemeStack Y.left).toSchPseudofunctor :=
    { app := fun V => CategoryTheory.Functor.toCatHom
        { obj := fun x => ⟨⟨pt V x⟩⟩
          map := fun k => Discrete.eqToHom (map_eq V k)
          map_id := fun _ => Discrete.hom_eq
          map_comp := fun _ _ => Discrete.hom_eq }
      naturality := fun v => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (ULift.ext (Discrete.ext (pull_eq v x))))
        (fun _ => Discrete.hom_eq))
      naturality_naturality := fun _ => by
        apply Cat.Hom₂.ext
        ext x
        exact Discrete.hom_eq
      naturality_id := fun V => cat_strongTrans_nat_id_ext _ _ _ (fun _ => Discrete.hom_eq)
      naturality_comp := fun v w =>
        cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun _ => Discrete.hom_eq) }
  refine ⟨F, ?_⟩
  apply IsMixedStableMapTargetMap.intro
  intro T g ξ m e0 c α i σ
  exact slice_comp T g ξ m e0 c α

end HodgeAtoms
