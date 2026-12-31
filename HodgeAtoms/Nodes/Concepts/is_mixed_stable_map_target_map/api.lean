module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
import all HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Pointwise evaluation of `IsMixedStableMapTargetMap`. -/
theorem IsMixedStableMapTargetMap.apply {B : Scheme.{0}} {Y : Over B} {n : ℕ}
    {M : SchPseudofunctor.{0}}
    {Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    {p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).StrongTrans
      (schemeStack Y.left).toSchPseudofunctor}
    (hF : IsMixedStableMapTargetMap Y n Φ p₀ mp F)
    (T : Scheme.{0}) (g : T ⟶ B)
    (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩)
    (m : M.obj ⟨op T⟩)
    (e : (Φ.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ)
    (c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩)
    (α : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
      (((universalPrestableCurve.{0} n).projectionOver B).app ⟨op (Over.mk g)⟩).toFunctor.obj c) :
    let q₀ := (universalPrestableCurve.{0} n).projectionOver B
    let i : ((Φ ≫ sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.obj m ≅
        ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c) :=
      ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
        (inclFibre T g).mapIso α ≪≫
        eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm
    let σ : T ⟶ ξ.obj.of.obj.curve.total :=
      yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
        ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom)
    ((F.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i⟩).down.as =
      σ ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.hom g :=
  hF T g ξ m e c α


/-- Introduction of `IsMixedStableMapTargetMap` from its pointwise form. -/
theorem IsMixedStableMapTargetMap.intro {B : Scheme.{0}} {Y : Over B} {n : ℕ}
    {M : SchPseudofunctor.{0}}
    {Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
    {p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).StrongTrans
      (schemeStack Y.left).toSchPseudofunctor}
    (h : ∀ (T : Scheme.{0}) (g : T ⟶ B)
      (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩)
      (m : M.obj ⟨op T⟩)
      (e : (Φ.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ)
      (c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩)
      (α : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅
        (((universalPrestableCurve.{0} n).projectionOver B).app ⟨op (Over.mk g)⟩).toFunctor.obj c),
      let i : ((Φ ≫ sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.obj m ≅
          ((sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)).app ⟨op T⟩).toFunctor.obj
            ((inclFibre T g).obj c) :=
        ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
          (inclFibre T g).mapIso α ≪≫
          eqToIso (CategoryTheory.Functor.congr_obj
            (sliceMap_inclFibre_eq ((universalPrestableCurve.{0} n).projectionOver B) T g) c).symm
      let σ : T ⟶ ξ.obj.of.obj.curve.total :=
        yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
          ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom)
      ((F.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i⟩).down.as =
        σ ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.hom g) :
    IsMixedStableMapTargetMap Y n Φ p₀ mp F := h

end HodgeAtoms
