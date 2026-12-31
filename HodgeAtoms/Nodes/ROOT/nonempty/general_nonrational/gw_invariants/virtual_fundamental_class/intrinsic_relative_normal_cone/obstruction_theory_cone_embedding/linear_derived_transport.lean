module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_inverse.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_truncated_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.transported_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.truncated_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_derived_roof
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
section Tie
set_option quotPrecheck false in
set_option hygiene false in
local notation "ModR" => SheafOfModules.{1} (ringCatSheaf O)
set_option quotPrecheck false in
set_option hygiene false in
local notation "AbS" => Sheaf J AddCommGrpCat.{1}
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wf" => SheafOfModules.toSheaf (ringCatSheaf O)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qmod" => DerivedCategory.Q (C := ModR)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qab" => DerivedCategory.Q (C := AbS)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Kr" => (Functor.objPreimage Qmod AD : CochainComplex ModR ℤ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Aim" => (Functor.obj (Functor.mapDerivedCategory Wf) AD)
set_option quotPrecheck false in
set_option hygiene false in
local notation "KAb" => (Functor.objPreimage Qab Aim : @CochainComplex AbS _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ (@sheafIsAbelian C0 _ AddCommGrpCat.{1} _ _ J _).toPreadditive) ℤ _ _)
set_option quotPrecheck false in
set_option hygiene false in
local notation "pureS" => (multiplicativeScalarRestrictionSection (ringCatSheaf O).obj).toFunctor
set_option quotPrecheck false in
set_option hygiene false in
local notation "Hz" => derivedPicardDiagram J
set_option quotPrecheck false in
set_option hygiene false in
local notation "hz" => (fun K => (by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _ : (derivedPicardDiagram J K).Transition))
set_option quotPrecheck false in
set_option hygiene false in
local notation "trA" => transportedGoodTruncationArrow (A := AbS)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (@sheafIsAbelian C0 _ AddCommGrpCat.{1} _ _ J _).toPreadditive)
set_option quotPrecheck false in
set_option hygiene false in
local notation "trM" => goodTruncationArrow ModR
set_option quotPrecheck false in
set_option hygiene false in
local notation "RK" => Functor.obj (letI : Functor.PreservesZeroMorphisms Wf := inferInstance
        Functor.mapHomologicalComplex Wf (ComplexShape.up ℤ)) Kr
set_option quotPrecheck false in
set_option hygiene false in
local notation "tM" => Functor.obj (Functor.mapArrow Wf) (Functor.obj trM Kr)

variable {C0 : Type 1} [Category.{1} C0]
    {J : GrothendieckTopology C0} (O : Sheaf J CommRingCat.{1})
    [GrothendieckTopology.HasSheafCompose J (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    [HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})]
    (AD : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O)))
set_option quotPrecheck false in
set_option hygiene false in
local notation "Lr" => (Functor.objPreimage Qmod BD : CochainComplex ModR ℤ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Bim" => (Functor.obj (Functor.mapDerivedCategory Wf) BD)
set_option quotPrecheck false in
set_option hygiene false in
local notation "LAb" => (Functor.objPreimage Qab Bim : @CochainComplex AbS _
    (@Preadditive.preadditiveHasZeroMorphisms _ _ (@sheafIsAbelian C0 _ AddCommGrpCat.{1} _ _ J _).toPreadditive) ℤ _ _)

open Pseudofunctor.CoGrothendieck (map)

attribute [local irreducible] Functor.objPreimage goodTruncationArrow transportComplexZero in
set_option cleanup.letToHave false in
/-- A derived module map acts by a scalar-compatible map up to isomorphism
on total categories for presentations satisfying the derived comparison. -/
theorem linearDerivedRoof_transport (BD : DerivedCategory.{1} ModR) (φ : AD ⟶ BD)
    {G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab)}
    {c : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L)}
    (hG : IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@c))
    {P Q : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{1,2}}
    (eP : P = (Hz KAb).diagram) (eQ : Q = (Hz LAb).diagram)
    (α : P ⟶ Q)
    (hα : HEq α (@G KAb LAb ((Functor.objObjPreimageIso Qab Aim).hom ≫
      (Functor.mapDerivedCategory Wf).map φ ≫ (Functor.objObjPreimageIso Qab Bim).inv)).toStrongTrans)
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q) :
    let MD := (moduleQuotient_linearPicard O (Functor.obj trM Kr).hom).choose
    let ME := (moduleQuotient_linearPicard O (Functor.obj trM Lr).hom).choose
    ∀ (F : PicardStackMorphism P _
        (fun c => LP.monoidal c.as.unop) (fun c => MD.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => MD.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => MD.restrictionMonoidal f))
      (V : PicardStackMorphism Q _
        (fun c => LQ.monoidal c.as.unop) (fun c => ME.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => ME.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => ME.restrictionMonoidal f)),
      (∀ c : C0, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      (∀ c : C0, (V.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility LP MD F →
      PicardStackScalarCompatibility LQ ME V →
      DerivedTie O AD F.toStrongTrans →
      DerivedTie O BD V.toStrongTrans →
      ∃ H : PicardStackMorphism P Q
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        Nonempty (PicardStackScalarCompatibility LP LQ H) ∧
        Nonempty (map H.toStrongTrans ≅ map α) := by
  subst P
  subst Q
  obtain rfl := eq_of_heq hα
  exact linearDerivedRoof O AD BD φ hG LP LQ

end Tie
end HodgeAtoms.Stack
