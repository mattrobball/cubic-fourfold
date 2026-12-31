module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction

/-! # Comparing composite maps out of a slice extension via slice-presentation squares -/

public section

open CategoryTheory Opposite Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Given a slice inclusion `iM` of `M` into its slice extension with lifted comparison `jM`,
two composites `A ≫ R` and `D ≫ B` out of `sliceExtension M` are isomorphic whenever all four
maps intertwine the corresponding slice maps `a`, `r`, `q`, `b` along `jM`, `jN`, `J`, `K` and
`a ≫ r ≅ q ≫ b`. -/
@[blueprint "HodgeAtoms.Stack.slicePresentation_mark_comp"]
theorem slicePresentation_mark_comp {C : Type 1} [Category.{0} C] {S : C}
    {M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {N U V : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iM : M ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M)}
    (hiM : IsSliceInclusion.{1, 0, 0, 1} M iM)
    (jM : M.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M).comp catULift.{1}))
    (eM : ∀ T, jM.app T ≅ (liftStrongTrans.{1} iM).app T)
    (hjM : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (M.comp catULift.{1}).map f ◁ (eM b).hom ≫ ((liftStrongTrans.{1} iM).naturality f).hom =
        (jM.naturality f).hom ≫ (eM a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp
            ((sliceExtension M).comp catULift.{1})).map f)
    {jN : N ⟶ (Over.forget S).op.toPseudofunctor.comp (X.comp catULift.{1})}
    {J : U ⟶ (Over.forget S).op.toPseudofunctor.comp (P.comp catULift.{1})}
    {K : V ⟶ (Over.forget S).op.toPseudofunctor.comp (Q.comp catULift.{1})}
    {q : M.comp catULift.{1} ⟶ N} {r : U ⟶ V}
    {D : sliceExtension M ⟶ X} {R : P ⟶ Q}
    {a : M.comp catULift.{1} ⟶ U} {b : N ⟶ V}
    {A : sliceExtension M ⟶ P} {B : X ⟶ Q}
    (hD : Nonempty (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} D) ≅
      q ≫ jN))
    (hR : Nonempty (J ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} R) ≅
      r ≫ K))
    (hA : Nonempty (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} A) ≅
      a ≫ J))
    (hB : Nonempty (jN ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} B) ≅
      b ≫ K))
    (hab : Nonempty (a ≫ r ≅ q ≫ b)) :
    Nonempty (A ≫ R ≅ D ≫ B) := by
  let abs := (Over.forget S).op.toPseudofunctor
  obtain ⟨eD⟩ := hD
  obtain ⟨eR⟩ := hR
  obtain ⟨eA⟩ := hA
  obtain ⟨eB⟩ := hB
  obtain ⟨eab⟩ := hab
  obtain ⟨wAR⟩ := nonempty_whiskerLeft_vcomp_iso abs (liftStrongTrans_vcomp_iso.{1} A R)
  obtain ⟨wDB⟩ := nonempty_whiskerLeft_vcomp_iso abs (liftStrongTrans_vcomp_iso.{1} D B)
  have hLHS : jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (A ≫ R)) ≅ q ≫ (b ≫ K) :=
    whiskerLeftIso jM wAR ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso eA _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso a eR ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso eab K ≪≫
      α_ _ _ _
  have hRHS : jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (D ≫ B)) ≅ q ≫ (b ≫ K) :=
    whiskerLeftIso jM wDB ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso eD _ ≪≫
      α_ _ _ _ ≪≫
      whiskerLeftIso q eB
  obtain ⟨hLift⟩ := iso_of_liftedSliceInclusion_restriction hiM jM eM hjM ⟨hLHS ≪≫ hRHS.symm⟩
  have hUnlift : unliftStrongTrans.{1} (liftStrongTrans.{1} (A ≫ R)) ≅
      unliftStrongTrans.{1} (liftStrongTrans.{1} (D ≫ B)) :=
    unliftStrongTransIso hLift
  obtain ⟨hu1⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (A ≫ R)
  obtain ⟨hu2⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} (D ≫ B)
  exact ⟨hu1.symm ≪≫ hUnlift ≪≫ hu2⟩

end HodgeAtoms.Stack
