module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.values
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- The target map of a family of stable maps to `Y` over `B` is a map over `B`: followed by `Y ⟶ B` it
is the structure map of the universal curve. -/
theorem IsMixedStableMapTargetMap.nonempty_comp_base {B : Scheme.{0}} {Y : Over B} {n : ℕ}
    [(stableMapObjectProperty Y.hom n).IsClosedUnderMapObj] {M : SchPseudofunctor.{0}}
    {Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    {p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).StrongTrans
      (schemeStack Y.left).toSchPseudofunctor} (hF : IsMixedStableMapTargetMap Y n Φ p₀ mp F) :
    Nonempty ((F ≫ schemeStackMap Y.hom : _ ⟶ (schemeStack B).toSchPseudofunctor) ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)) ≫
          sliceToBase ((universalPrestableCurve.{0} n).over B)) := by
  obtain ⟨b, c₁, e, τ, -, -, -, hτ, -, hv⟩ := exists_mixedTarget_values Y n p₀ mp
  refine ⟨strongTransIsoSchemeStackOfObjEq (fun T x => ?_)⟩
  obtain ⟨m, c, j⟩ := x
  have hL : (((F ≫ schemeStackMap Y.hom : _ ⟶ (schemeStack B).toSchPseudofunctor).app
        ⟨op T⟩).toFunctor.obj ⟨m, c, j⟩).down.as
      = ((F.app ⟨op T⟩).toFunctor.obj ⟨m, c, j⟩).down.as ≫ Y.hom :=
    schemeStackMap_point_down_as Y.hom ⟨op T⟩ _
  have hR : (((TauCeti.Stack.twoFiberProduct.snd (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)) ≫
          sliceToBase ((universalPrestableCurve.{0} n).over B)).app ⟨op T⟩).toFunctor.obj
        ⟨m, c, j⟩).down.as
      = (((sliceToBase ((universalPrestableCurve.{0} n).over B)).app ⟨op T⟩).toFunctor.obj
          c).down.as := by rfl
  -- The stable map lies over its base, and the pullback is over `B`.
  have hmap : (fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.map ≫
        pullback.fst Y.hom (fib[Φ, ⟨op T⟩].obj m).1.base.hom ≫ Y.hom
      = (fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.curve.toBase ≫
        (fib[Φ, ⟨op T⟩].obj m).1.base.hom := by
    rw [pullback.condition, ← Category.assoc, (fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.w]
  -- The section, transported to the curve of the stable map, followed by the structure
  -- map of that curve is the identity: `τ` is over `T`, the family map is over `T`,
  -- and the section is a section.
  have hpre : yoneda.preimage ((fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
        (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
          fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
          (τ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩).hom) ≫
      ((fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.curve.toBase ≫
        eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
          (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2)) = 𝟙 T := by
    have hτ' := hτ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩
    have hfam : (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
          fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
        (MarkedCurveSections.familyOf (fib[sliceExtensionMap p₀ ≫ b, ⟨op T⟩].obj
          (fib[Φ, ⟨op T⟩].obj m))).space.hom.hom
      = (MarkedCurveSections.familyOf
          (((c₁ ≫ (universalPrestableCurve.{0} n).data.projection).app ⟨op T⟩).toFunctor.obj
            c)).space.hom.hom := by
      have hw := congrArg (·.hom) (Over.w (MarkedCurveSections.familyHom
        ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫ fib[b, ⟨op T⟩].map j.inv)))
      exact hw
    have hsec : (fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
        (MarkedCurveSections.familyOf
          (((c₁ ≫ (universalPrestableCurve.{0} n).data.projection).app ⟨op T⟩).toFunctor.obj
            c)).space.hom.hom
      = 𝟙 (yoneda.obj T) :=
      congrArg (·.hom) (fib[c₁, ⟨op T⟩].obj c).val.id
    have key : yoneda.map (yoneda.preimage ((fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
            (τ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩).hom) ≫
        ((fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.curve.toBase ≫
          eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
            (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2)))
      = 𝟙 (yoneda.obj T) := by
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage]
      simp only [Category.assoc, hτ', hfam, hsec]
    have hpreid := Functor.preimage_map (F := yoneda) (yoneda.preimage
      ((fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
        (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
          fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
          (τ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩).hom) ≫
      ((fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.curve.toBase ≫
        eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
          (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2)))
    rw [key, ← CategoryTheory.Functor.map_id, CategoryTheory.Functor.preimage_map] at hpreid
    exact hpreid.symm
  -- The remaining base map is the structure map of `Φ m`, which equals that of `c`
  -- because `j` identifies their images in the prestable curves.
  have hfin : eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
        (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
        (fib[Φ, ⟨op T⟩].obj m).1.base.hom
      = (((sliceToBase ((universalPrestableCurve.{0} n).over B)).app ⟨op T⟩).toFunctor.obj
          c).down.as := by
    have e1 : (((sliceToBase ((universalPrestableCurve.{0} n).over B)).app
          ⟨op T⟩).toFunctor.obj c).down.as
        = (((sliceToBase (prestableCurveStack n B)).app ⟨op T⟩).toFunctor.obj
          (fib[sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B),
            ⟨op T⟩].obj c)).down.as :=
      congrArg (fun α => (((α.app ⟨op T⟩).toFunctor.obj c).down.as))
        (sliceExtensionMap_comp_sliceToBase
          ((universalPrestableCurve.{0} n).projectionOver B)).symm
    have e2 : (((sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app
          ⟨op T⟩).toFunctor.obj (fib[Φ, ⟨op T⟩].obj m)).down.as
        = (((sliceToBase (prestableCurveStack n B)).app ⟨op T⟩).toFunctor.obj
          (fib[Φ ≫ sliceExtensionMap p₀, ⟨op T⟩].obj m)).down.as :=
      congrArg (fun α => (((α.app ⟨op T⟩).toFunctor.obj (fib[Φ, ⟨op T⟩].obj m)).down.as))
        (sliceExtensionMap_comp_sliceToBase p₀).symm
    have e3' : ∀ {U : Scheme.{0}}
        (a : (totalProj (stableMapSlicePseudofunctor Y.hom n)).Fiber U),
        eqToHom a.2 ≫ (((sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app
            ⟨op U⟩).toFunctor.obj a).down.as
          = a.1.base.hom := by
      intro U a
      rcases a with ⟨A, rfl⟩
      exact Category.id_comp _
    have e3 : (((sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app
          ⟨op T⟩).toFunctor.obj (fib[Φ, ⟨op T⟩].obj m)).down.as
        = eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
            (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
          (fib[Φ, ⟨op T⟩].obj m).1.base.hom := by
      have h := e3' (show (totalProj (stableMapSlicePseudofunctor Y.hom n)).Fiber T from
        fib[Φ, ⟨op T⟩].obj m)
      calc (((sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app
              ⟨op T⟩).toFunctor.obj (fib[Φ, ⟨op T⟩].obj m)).down.as
          = eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
              (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
            (eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
              (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2) ≫
              (((sliceToBase (stableMapSlicePseudofunctor Y.hom n)).app
                ⟨op T⟩).toFunctor.obj (fib[Φ, ⟨op T⟩].obj m)).down.as) := by
            simp [← Category.assoc]
        _ = eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
              (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
            (fib[Φ, ⟨op T⟩].obj m).1.base.hom :=
          congrArg _ h
    have e4 : SliceExtension.g (show (totalProj (prestableCurveStack n B)).Fiber T from
          fib[Φ ≫ sliceExtensionMap p₀, ⟨op T⟩].obj m)
        = SliceExtension.g (show (totalProj (prestableCurveStack n B)).Fiber T from
          fib[sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B),
            ⟨op T⟩].obj c) :=
      SliceExtension.g_eq_of_hom j.hom
    have e5 : ∀ a : (sliceExtension (prestableCurveStack n B)).obj ⟨op T⟩,
        (((sliceToBase (prestableCurveStack n B)).app ⟨op T⟩).toFunctor.obj a).down.as
          = SliceExtension.g (show (totalProj (prestableCurveStack n B)).Fiber T from a) :=
      fun a => rfl
    rw [e1, e5, ← e4, ← e5, ← e2, e3]
  rw [hL, hR, hv Φ F hF T m c j]
  calc (yoneda.preimage ((fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
            (τ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩).hom) ≫
        (fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.map ≫
          pullback.fst Y.hom (fib[Φ, ⟨op T⟩].obj m).1.base.hom) ≫ Y.hom
      = yoneda.preimage ((fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
            (τ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩).hom) ≫
        ((fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.curve.toBase ≫
          (fib[Φ, ⟨op T⟩].obj m).1.base.hom) := by
        simp only [Category.assoc, hmap]
    _ = (yoneda.preimage ((fib[c₁, ⟨op T⟩].obj c).val.section_.hom ≫
          (MarkedCurveSections.familyHom ((e.inv.as.app ⟨op T⟩).toNatTrans.app c ≫
            fib[b, ⟨op T⟩].map j.inv)).left.hom ≫
            (τ ⟨T, fib[Φ, ⟨op T⟩].obj m⟩).hom) ≫
        ((fib[Φ, ⟨op T⟩].obj m).1.fiber.obj.of.obj.curve.toBase ≫
          eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
            (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2))) ≫
        (eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
            (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
          (fib[Φ, ⟨op T⟩].obj m).1.base.hom) := by
        simp [Category.assoc]
    _ = 𝟙 T ≫ (eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
            (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
          (fib[Φ, ⟨op T⟩].obj m).1.base.hom) := by rw [hpre]
    _ = eqToHom ((⟨T, fib[Φ, ⟨op T⟩].obj m⟩ :
            (sliceExtension (stableMapSlicePseudofunctor Y.hom n)).CoGrothendieck).fiber.2).symm ≫
          (fib[Φ, ⟨op T⟩].obj m).1.base.hom := Category.id_comp _
    _ = (((sliceToBase ((universalPrestableCurve.{0} n).over B)).app ⟨op T⟩).toFunctor.obj
          c).down.as := hfin


end HodgeAtoms
