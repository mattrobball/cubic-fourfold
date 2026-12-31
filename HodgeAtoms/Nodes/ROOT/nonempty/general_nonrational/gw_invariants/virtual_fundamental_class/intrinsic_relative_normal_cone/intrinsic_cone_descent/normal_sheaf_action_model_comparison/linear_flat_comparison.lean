module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_quotient_linear_picard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_cospan.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import StacksFrontier.Deformation.ToposThickening.IdealKernelExistence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.module_truncation_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence

public noncomputable section
set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Given scalar-compatible lifts of additive pushforwards, compare linear stacks presented by the module quotients of two representatives
of isomorphic derived objects. The comparison preserves the specified scalars. -/
theorem linearFlatComparison_of_pushforwards
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf O))]
    (lift : ∀ {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (m : d ⟶ e),
      let Ld := quotientPicardLinear O d.hom
      let Le := quotientPicardLinear O e.hom
      ∃ (F : PicardStackMorphism
          (abelianQuotientStack J
            ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.left)
            ((SheafOfModules.toSheaf (ringCatSheaf O)).obj d.right)
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map d.hom))
          (abelianQuotientStack J
            ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.left)
            ((SheafOfModules.toSheaf (ringCatSheaf O)).obj e.right)
            ((SheafOfModules.toSheaf (ringCatSheaf O)).map e.hom))
          (fun c => Ld.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
          (fun c => Ld.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
          (fun f => Ld.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f)),
        Nonempty (PicardStackScalarCompatibility Ld Le F) ∧
        ∃ g : (PicardStackDiagram.ofArrow J
            ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d)).Hom
          (PicardStackDiagram.ofArrow J
            ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj e))
          (quotientPicardRestriction J _) (quotientPicardRestriction J _),
          IsAdditiveQuotientPushforward J
            ((SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.map m) g ∧
          F.toStrongTrans = g.toStrongTrans)
    {K L : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ}
    (α : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L)
    {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))}
    (hd : d = (goodTruncationArrow _).obj K)
    (he : e = (goodTruncationArrow _).obj L)
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q) :
    let MD := (moduleQuotient_linearPicard O d.hom).choose
    let ME := (moduleQuotient_linearPicard O e.hom).choose
    ∀ (F : PicardStackMorphism P _
        (fun c => LP.monoidal c.as.unop) (fun c => MD.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => MD.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => MD.restrictionMonoidal f))
      (G : PicardStackMorphism Q _
        (fun c => LQ.monoidal c.as.unop) (fun c => ME.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => ME.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => ME.restrictionMonoidal f)),
      (∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      (∀ c : C, (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility LP MD F →
      PicardStackScalarCompatibility LQ ME G →
      ∃ H : PicardStackMorphism P Q
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        (∀ c : C, (H.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility LP LQ H) := by
  dsimp only
  rw [(moduleQuotient_linearPicard O d.hom).choose_spec.1,
      (moduleQuotient_linearPicard O e.hom).choose_spec.1]
  subst d
  subst e
  intro F G hF hG KF KG
  have along : ∀ {K L : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ}
    (f : K ⟶ L) (hf : IsIso ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf O))).map f)),
    let dK := (goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))).obj K
    let dL := (goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))).obj L
    let LK := quotientPicardLinear O dK.hom
    let LL := quotientPicardLinear O dL.hom
    ∃ F : PicardStackMorphism
        (abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj dK.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj dK.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map dK.hom))
        (abelianQuotientStack J
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj dL.left)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).obj dL.right)
          ((SheafOfModules.toSheaf (ringCatSheaf O)).map dL.hom))
        (fun c => LK.monoidal c.as.unop) (fun c => LL.monoidal c.as.unop)
        (fun c => LK.symmetric c.as.unop) (fun c => LL.symmetric c.as.unop)
        (fun f => LK.restrictionMonoidal f) (fun f => LL.restrictionMonoidal f),
      (∀ U : C, (F.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility LK LL F) := by
    intro K L f hf
    let dK := (goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))).obj K
    let dL := (goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))).obj L
    let m : dK ⟶ dL := (goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))).map f
    obtain ⟨F, hcompat, g, hg, hFg⟩ := lift m
    have hgEq : PicardStackDiagram.IsEquivalence g :=
      moduleTruncationPushforward_isEquivalence (ringCatSheaf O) f hf g hg
    refine ⟨F, fun U => ?_, hcompat⟩
    rw [hFg]
    exact hgEq.app_isEquivalence ⟨op U⟩

  obtain ⟨M, g, t, htiso, hfac⟩ :=
    Stacks.Deformation.ComplexLift.exists_roof_of_derived_hom α.hom
  haveI : IsIso ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf O))).map t) := htiso
  have hgiso : IsIso ((DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf O))).map g) := by
    rw [← hfac]
    infer_instance
  obtain ⟨Fg, hFgeq, ⟨K_Fg⟩⟩ := along g hgiso
  obtain ⟨Ft, hFteq, ⟨K_Ft⟩⟩ := along t htiso
  obtain ⟨T, hT, ⟨KT⟩⟩ := PicardStackScalarCompatibility.exists_equivalence_of_cospan _ _ _ Fg Ft
    hFgeq hFteq K_Fg K_Ft
  refine PicardStackScalarCompatibility.exists_equivalence_of_cospan LP LQ _
    (F.comp T) G ?_ hG (PicardStackScalarCompatibility.comp _ _ _ F T KF KT) KG
  intro c
  letI := hF c
  letI := hT c
  exact Functor.isEquivalence_trans (F.toStrongTrans.app ⟨op c⟩).toFunctor
    (T.toStrongTrans.app ⟨op c⟩).toFunctor

end HodgeAtoms.Stack
