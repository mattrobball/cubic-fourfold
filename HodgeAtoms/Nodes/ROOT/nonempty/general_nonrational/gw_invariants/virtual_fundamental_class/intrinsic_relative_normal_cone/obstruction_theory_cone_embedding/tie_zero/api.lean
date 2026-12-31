module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.zero_reflection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.picard_zero_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.additive_tie.api
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_quotient_linear_picard.data
import all HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.pullback_data
import all HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack.linear_picard_transport.data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data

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

set_option cleanup.letToHave false in
/-- The derived comparison can be chosen to detect the prescribed additive zero
on any linear structure transported along that comparison. -/
theorem derivedTie_zero (P : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{1, 2})
    (e : P = (Hz KAb).diagram)
    (A : PicardZeroData P)
    (hA : HEq A (PicardZeroData.ofDiagram (Hz KAb) ((fun K => (by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _ : (derivedPicardDiagram J K).Transition)) KAb))) :
    let M := (moduleQuotient_linearPicard O (Functor.obj trM Kr).hom).choose
    ∃ u : P ⟶ abelianQuotientStack J (tM).left (tM).right (tM).hom,
      (∀ z : C0, (u.app ⟨op z⟩).toFunctor.IsEquivalence) ∧ DerivedTie O AD u ∧
      ∀ (L : StructureSheafLinearPicardStack J O P)
        (F : PicardStackMorphism P _
          (fun z => L.monoidal z.as.unop) (fun z => M.monoidal z.as.unop)
          (fun z => L.symmetric z.as.unop) (fun z => M.symmetric z.as.unop)
          (fun f => L.restrictionMonoidal f) (fun f => M.restrictionMonoidal f)),
        F.toStrongTrans = u → MatchesPicardZero L A := by
  subst P
  obtain rfl := eq_of_heq hA
  dsimp only
  rw [(moduleQuotient_linearPicard O (Functor.obj trM Kr).hom).choose_spec.1]
  obtain ⟨w, he, ht⟩ := derivedTie_additive O AD
  refine ⟨w.toStrongTrans, he, ht, ?_⟩
  intro L F hF
  apply matchesPicardZero_of_equivalence L (quotientPicardLinear O (Functor.obj trM Kr).hom) _ F
  · rw [hF]
    exact he
  · rw [hF]
    have h := PicardStackDiagram.Hom.preservesZeroData w
    dsimp only at h
    rw [PicardZeroData.ofDiagram_def (PicardStackDiagram.ofArrow J tM)] at h
    exact h

end Tie

end HodgeAtoms.Stack
