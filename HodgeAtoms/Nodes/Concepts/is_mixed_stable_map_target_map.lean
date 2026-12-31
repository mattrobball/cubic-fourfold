module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The target map on the universal curve: at a point made of a stable map `ξ` to `Y/B`, a point
`t` of the universal curve and an identification of the two curves, the value of `F` is the value
of `ξ` at `t`. -/
@[blueprint "is_mixed_stable_map_target_map"]
def IsMixedStableMapTargetMap {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {M : SchPseudofunctor.{0}}
    (Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))).StrongTrans
      (schemeStack Y.left).toSchPseudofunctor) : Prop :=
  let q₀ := (universalPrestableCurve.{0} n).projectionOver B
  ∀ (T : Scheme.{0}) (g : T ⟶ B)
    (ξ : (stableMapSlicePseudofunctor Y.hom n).obj ⟨op (Over.mk g)⟩)
    (m : M.obj ⟨op T⟩)
    (e : (Φ.app ⟨op T⟩).toFunctor.obj m ≅ (inclFibre T g).obj ξ)
    (c : ((universalPrestableCurve.{0} n).over B).obj ⟨op (Over.mk g)⟩)
    (α : (p₀.app ⟨op (Over.mk g)⟩).toFunctor.obj ξ ≅ (q₀.app ⟨op (Over.mk g)⟩).toFunctor.obj c),
    let i : ((Φ ≫ sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.obj m ≅
        ((sliceExtensionMap q₀).app ⟨op T⟩).toFunctor.obj ((inclFibre T g).obj c) :=
      ((sliceExtensionMap p₀).app ⟨op T⟩).toFunctor.mapIso e ≪≫
        eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq p₀ T g) ξ) ≪≫
        (inclFibre T g).mapIso α ≪≫
        eqToIso (Functor.congr_obj (sliceMap_inclFibre_eq q₀ T g) c).symm
    let σ : T ⟶ ξ.obj.of.obj.curve.total :=
      yoneda.preimage (c.val.section_.hom ≫ (MarkedCurveSections.familyHom α.inv).left.hom ≫
        ((mp.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app ξ).hom.iso.hom.1.left.hom)
    ((F.app ⟨op T⟩).toFunctor.obj ⟨m, (inclFibre T g).obj c, i⟩).down.as =
      σ ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.hom g

end HodgeAtoms
