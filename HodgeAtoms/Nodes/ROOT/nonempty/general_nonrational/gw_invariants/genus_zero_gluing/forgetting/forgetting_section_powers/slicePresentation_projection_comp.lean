module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso

/-! # Compatibility of projections across slice presentations -/

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Given slice presentations over two distinct slice bases `M` and `N`, if maps `R : P ⟶ Q`
and `D : sliceExtension M ⟶ sliceExtension N` as well as projections `A : P ⟶ sliceExtension M`
and `B : Q ⟶ sliceExtension N` restrict to a commuting square `r ≫ b ≅ a ≫ liftStrongTrans q`
on the slice level, then `R ≫ B ≅ A ≫ D`. -/
theorem slicePresentation_projection_comp
    {S : Scheme.{0}}
    {M N : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U V : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {P Q : SchPseudofunctor.{0}}
    {iU : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U)}
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U iU)
    (eU : sliceExtension U ⟶ P.comp catULift.{1})
    (heU : ∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence)
    (K : V ⟶ (Over.forget S).op.toPseudofunctor.comp (Q.comp catULift.{1}))
    (jM : M.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension M).comp catULift.{1}))
    (jN : N.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension N).comp catULift.{1}))
    (q : M ⟶ N)
    (r : U ⟶ V)
    (D : sliceExtension M ⟶ sliceExtension N)
    (R : P ⟶ Q)
    (a : U ⟶ M.comp catULift.{1})
    (b : V ⟶ N.comp catULift.{1})
    (A : P ⟶ sliceExtension M)
    (B : Q ⟶ sliceExtension N)
    (hD : Nonempty (jM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} D) ≅
      liftStrongTrans.{1} q ≫ jN))
    (hR : Nonempty ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} R) ≅ r ≫ K))
    (hA : Nonempty ((iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft eU) ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} A) ≅ a ≫ jM))
    (hB : Nonempty (K ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} B) ≅
      b ≫ jN))
    (hrb : Nonempty (r ≫ b ≅ a ≫ liftStrongTrans.{1} q)) :
    Nonempty (R ≫ B ≅ A ≫ D) := by
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let J : U ⟶ abs.comp (P.comp catULift.{1}) := iU ≫ abs.whiskerLeft eU
  let qL : M.comp catULift.{1} ⟶ N.comp catULift.{1} := liftStrongTrans.{1} q
  let DL := abs.whiskerLeft (liftStrongTrans.{1} D)
  let RL := abs.whiskerLeft (liftStrongTrans.{1} R)
  let AL := abs.whiskerLeft (liftStrongTrans.{1} A)
  let BL := abs.whiskerLeft (liftStrongTrans.{1} B)
  obtain ⟨eD⟩ := hD
  obtain ⟨eR⟩ := hR
  obtain ⟨eA⟩ := hA
  obtain ⟨eB⟩ := hB
  obtain ⟨erb⟩ := hrb
  obtain ⟨eCompRB⟩ : Nonempty
      (abs.whiskerLeft (liftStrongTrans.{1} (R ≫ B)) ≅ RL ≫ BL) :=
    nonempty_whiskerLeft_vcomp_iso abs (liftStrongTrans_vcomp_iso.{1} R B)
  obtain ⟨eCompAD⟩ : Nonempty
      (abs.whiskerLeft (liftStrongTrans.{1} (A ≫ D)) ≅ AL ≫ DL) :=
    nonempty_whiskerLeft_vcomp_iso abs (liftStrongTrans_vcomp_iso.{1} A D)
  obtain ⟨eSplitRB⟩ := nonempty_whiskerLeft_comp_iso abs eU (liftStrongTrans.{1} (R ≫ B))
  obtain ⟨eSplitAD⟩ := nonempty_whiskerLeft_comp_iso abs eU (liftStrongTrans.{1} (A ≫ D))
  have hLHS :
      iU ≫ abs.whiskerLeft (eU ≫ liftStrongTrans.{1} (R ≫ B)) ≅ a ≫ (qL ≫ jN) :=
    whiskerLeftIso iU eSplitRB ≪≫
    (α_ iU (abs.whiskerLeft eU) (abs.whiskerLeft (liftStrongTrans.{1} (R ≫ B)))).symm ≪≫
    whiskerLeftIso J eCompRB ≪≫
    (α_ J RL BL).symm ≪≫
    whiskerRightIso eR BL ≪≫
    α_ r K BL ≪≫
    whiskerLeftIso r eB ≪≫
    (α_ r b jN).symm ≪≫
    whiskerRightIso erb jN ≪≫
    α_ a qL jN
  have hRHS :
      iU ≫ abs.whiskerLeft (eU ≫ liftStrongTrans.{1} (A ≫ D)) ≅ a ≫ (qL ≫ jN) :=
    whiskerLeftIso iU eSplitAD ≪≫
    (α_ iU (abs.whiskerLeft eU) (abs.whiskerLeft (liftStrongTrans.{1} (A ≫ D)))).symm ≪≫
    whiskerLeftIso J eCompAD ≪≫
    (α_ J AL DL).symm ≪≫
    whiskerRightIso eA DL ≪≫
    α_ a jM DL ≪≫
    whiskerLeftIso a eD
  obtain ⟨ebig⟩ := nonempty_iso_of_lift_restriction hiU eU heU ⟨hLHS ≪≫ hRHS.symm⟩
  have hu : unliftStrongTrans.{1} (liftStrongTrans.{1} (R ≫ B)) ≅
      unliftStrongTrans.{1} (liftStrongTrans.{1} (A ≫ D)) :=
    unliftStrongTransIso ebig
  obtain ⟨hu1⟩ : Nonempty (unliftStrongTrans.{1} (liftStrongTrans.{1} (R ≫ B)) ≅ R ≫ B) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso (R ≫ B)
  obtain ⟨hu2⟩ : Nonempty (unliftStrongTrans.{1} (liftStrongTrans.{1} (A ≫ D)) ≅ A ≫ D) :=
    nonempty_unliftStrongTrans_liftStrongTrans_iso (A ≫ D)
  exact ⟨hu1.symm ≪≫ hu ≪≫ hu2⟩

end HodgeAtoms.Stack
