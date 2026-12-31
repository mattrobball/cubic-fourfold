module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSlicePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.selectedPushforwardStackCoherence.components.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.assembly
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex.api
public import TauCeti.CategoryTheory.Sites.Descent.Over

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceInverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the chosen linear structure on the restricted truncation
quotient to the restricted Picard stack of the global complex. -/
theorem exists_restrictedLinearPicardInverse {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (J.over q) AddCommGrpCat.{1}] [(J.over q).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ) :
    let OU := O.over q
    let forget := SheafOfModules.toSheaf (ringCatSheaf OU)
    let forgetGlobal := SheafOfModules.toSheaf (ringCatSheaf O)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget q).op.toPseudofunctor.comp
      (picardStackOfComplex J additiveComplex)
    let trunc := (goodTruncationArrow _).obj Krep
    let sliceModules := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    let truncKU := sliceModules.mapArrow.obj trunc
    let adT := forget.mapArrow.obj truncKU
    let Qrestriction := abelianQuotientStack (J.over q) adT.left adT.right adT.hom
    let globalPicardTrunc := (goodTruncationArrow _).obj additiveComplex
    let truncComparison := goodTruncationArrowMapIso forgetGlobal Krep
    let sliceAb := J.overPullback AddCommGrpCat.{1} q
    let restrictedTruncComparison : adT ≅ sliceAb.mapArrow.obj globalPicardTrunc :=
      sliceAb.mapArrow.mapIso truncComparison
    let truncLinear := (moduleQuotient_linearPicard OU truncKU.hom).choose
    let sliceR : PicRestriction.StrongTrans
        (abelianQuotientStack (J.over q) (sliceAb.mapArrow.obj globalPicardTrunc).left
          (sliceAb.mapArrow.obj globalPicardTrunc).right
          (sliceAb.mapArrow.obj globalPicardTrunc).hom) :=
      abelianQuotientStackSliceRestriction J globalPicardTrunc.left
        globalPicardTrunc.right globalPicardTrunc.hom q
    let pushTransInv : (abelianQuotientStack (J.over q)
          (sliceAb.mapArrow.obj globalPicardTrunc).left
          (sliceAb.mapArrow.obj globalPicardTrunc).right
          (sliceAb.mapArrow.obj globalPicardTrunc).hom).StrongTrans Qrestriction :=
      selectedPushforwardStackCoherence J q
        (sliceAb.mapArrow.obj globalPicardTrunc).hom adT.hom
        restrictedTruncComparison.inv.left restrictedTruncComparison.inv.right
        restrictedTruncComparison.inv.w.symm
    ∃ (restrictedLinear : StructureSheafLinearPicardStack (J.over q) OU PicRestriction)
      (Fr0 : PicardStackMorphism PicRestriction Qrestriction
        (fun W => restrictedLinear.monoidal W.as.unop)
        (fun W => truncLinear.monoidal W.as.unop)
        (fun W => restrictedLinear.symmetric W.as.unop)
        (fun W => truncLinear.symmetric W.as.unop)
        (fun f => restrictedLinear.restrictionMonoidal f)
        (fun f => truncLinear.restrictionMonoidal f))
      (Fr : PicardStackMorphism Qrestriction PicRestriction
        (fun W => truncLinear.monoidal W.as.unop) (fun W => restrictedLinear.monoidal W.as.unop)
        (fun W => truncLinear.symmetric W.as.unop) (fun W => restrictedLinear.symmetric W.as.unop)
        (fun f => truncLinear.restrictionMonoidal f) (fun f => restrictedLinear.restrictionMonoidal f)),
      Fr0.toStrongTrans = Pseudofunctor.StrongTrans.vcomp sliceR pushTransInv ∧
      Nonempty (PicardStackScalarCompatibility restrictedLinear truncLinear Fr0) ∧
      Nonempty (PicardStackScalarCompatibility truncLinear restrictedLinear Fr) ∧
      (Fr.comp Fr0).IsIsomorphic PicardStackMorphism.id ∧
      (Fr0.comp Fr).IsIsomorphic PicardStackMorphism.id ∧
      (∀ W : Over q, (Fr0.toStrongTrans.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
      (∀ W : Over q, (Fr.toStrongTrans.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
      isPicardQuotientSliceComparison J q globalPicardTrunc adT restrictedTruncComparison Fr.toStrongTrans := by
  intro OU forget forgetGlobal additiveComplex PicRestriction trunc sliceModules truncKU adT
    Qrestriction globalPicardTrunc truncComparison sliceAb restrictedTruncComparison
    truncLinear sliceR pushTransInv
  obtain ⟨restrictedLinear, Fr0, hFr0eq, hFr0Compat, hFr0Fib⟩ :=
    exists_restrictedLinearPicard O q Krep
  obtain ⟨Fr, hFrCompat, hFr0Fr, hFrFr0⟩ :=
    PicardStackScalarCompatibility.exists_inverse restrictedLinear truncLinear Fr0
      hFr0Compat.some hFr0Fib
  refine ⟨restrictedLinear, Fr0, Fr, hFr0eq, hFr0Compat, ⟨hFrCompat⟩, hFrFr0, hFr0Fr, hFr0Fib, ?_, ?_⟩
  · intro c
    obtain ⟨ε1, hε1, -⟩ := hFrFr0
    obtain ⟨ε2, hε2, -⟩ := hFr0Fr
    exact Functor.IsEquivalence.mk' (Fr0.toStrongTrans.app ⟨op c⟩).toFunctor
      (Cat.Hom.toNatIso (@asIso _ _ _ _ (ε1.app ⟨op c⟩) (hε1 ⟨op c⟩))).symm
      (Cat.Hom.toNatIso (@asIso _ _ _ _ (ε2.app ⟨op c⟩) (hε2 ⟨op c⟩)))
  · obtain ⟨ε, hε, -⟩ := hFrFr0
    refine isPicardQuotientSliceComparison_of_inverse J q globalPicardTrunc adT
      restrictedTruncComparison Fr.toStrongTrans ?_
    let F : Qrestriction ⟶ PicRestriction := Fr.toStrongTrans
    have h : F ≫ Fr0.toStrongTrans ≅ 𝟙 Qrestriction :=
      Pseudofunctor.StrongTrans.isoMk (fun c => @asIso _ _ _ _ (ε.app c) (hε c))
        (fun f => ε.naturality f)
    exact (congrArg (fun k : PicRestriction ⟶ Qrestriction => F ≫ k ≅ 𝟙 Qrestriction) hFr0eq).mp h

end HodgeAtoms.Stack.CotangentLocal
