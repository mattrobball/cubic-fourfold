module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.multiplicative_scalar_restriction_section
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_fibrewise_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

universe vd in
/-- Keep the inverse additive diagram morphism in the comparison clause. -/
theorem tieClause_additive {C0 : Type 1} [Category.{1} C0] {J : GrothendieckTopology C0}
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X : Type*} {D : Type*} [Category.{vd} D] {Q : X → D}
    {H : X → PicardStackDiagram C0ᵒᵖ} {h : ∀ K, (H K).Transition}
    {T : X → Arrow (Sheaf J AddCommGrpCat.{1})}
    (hag : ∀ K, (⟨H K, h K⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T K), quotientPicardRestriction J (T K)⟩)
    {G : PicardStackDiagram.LocalizedMaps H h Q}
    (hG : ∀ {K L : X} (f : Q K ⟶ Q L), IsIso f → PicardStackDiagram.IsEquivalence (@G K L f))
    {K L : X} {A' : D} {e : Q L ≅ A'}
    {γ : Type vd} {j1 : γ} (hj : ∃ j : Q K ≅ A', HEq j j1)
    {μ : Type 1} {m : μ} {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    (hφ : ∃ φ : t ≅ T K, HEq φ.hom m)
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    {η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t)}
    (hη : PicardStackDiagram.IsEquivalence η)
    : ∃ u : (H L).Hom (PicardStackDiagram.ofArrow J t) (h L) (quotientPicardRestriction J t),
      (∀ z : C0, (u.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
      TieClause J T (@G) K L e j1 m η u.toStrongTrans := by
  have finalStep {C0 : Type 1} [Category.{1} C0] {J : GrothendieckTopology C0}
      [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
      [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
      {D' K1 K2 : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition} {h1 : K1.Transition}
      {h2 : K2.Transition}
      {t e : Arrow (Sheaf J AddCommGrpCat.{1})} (φ : t ≅ e)
      {η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t)}
      (hη : PicardStackDiagram.IsEquivalence η)
      {a : K1.Hom K2 h1 h2} (ha : PicardStackDiagram.IsEquivalence a)
      (hs : (⟨K1, h1⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J e, quotientPicardRestriction J e⟩) :
      ∃ (c : D'.Hom K1 hD' h1)
        (u : K2.Hom (PicardStackDiagram.ofArrow J t) h2 (quotientPicardRestriction J t))
        (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J e)
          (quotientPicardRestriction J t) (quotientPicardRestriction J e)),
        (∀ z : C0, (u.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
        PicardStackDiagram.IsEquivalence c ∧
        Nonempty (Pseudofunctor.CoGrothendieck.map (c.toStrongTrans ≫ a.toStrongTrans) ⋙
          Pseudofunctor.CoGrothendieck.map u.toStrongTrans ≅
          Pseudofunctor.CoGrothendieck.map η.toStrongTrans) ∧
        IsAdditiveQuotientPushforward J φ.hom g ∧ HEq c (η.comp g) := by
    cases hs
    obtain ⟨c, e2, hc, he, hce, hceq⟩ := composite_gen η
      (additiveQuotientPushforward J φ.hom) (additiveQuotientPushforward J φ.inv) a hη
      (additiveQuotientPushforward_iso_isEquivalence J φ)
      (additiveQuotientPushforward_iso_isEquivalence J φ.symm)
      (pushforward_comp_inv_isIsomorphic J φ) ha
    obtain ⟨_, -, -, hfib⟩ := diagramEquivalence_fibrewise he
    obtain ⟨σ⟩ := nonempty_iso_of_isIsomorphic hce
    refine ⟨c, e2, additiveQuotientPushforward J φ.hom, fun z => (hfib ⟨op z⟩).1, hc,
      ⟨(Pseudofunctor.CoGrothendieck.mapCompIso (c.toStrongTrans ≫ a.toStrongTrans)
        e2.toStrongTrans).symm ≪≫ NatIso.ofComponents (fun x => totalModificationComponent σ x) ?_⟩,
      additiveQuotientPushforward_spec J φ.hom, hceq⟩
    intro X Y f
    exact totalModificationComponent_naturality σ f
  obtain ⟨φ, hφ⟩ := hφ
  obtain ⟨j, hj⟩ := hj
  obtain ⟨c, u, g, hu, hc, hi, hg, hs⟩ :=
    finalStep φ hη (hG (j.hom ≫ e.inv) inferInstance) (hag K)
  exact ⟨u, hu, j, c, _, hc, HEq.rfl, hj, hi, φ.hom, g, c, hφ, hg, hs,
    PicardStackMorphism.IsIsomorphic.refl c⟩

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
/-- One may choose the derived comparison itself additive on the canonical diagrams,
before passing to total categories. -/
theorem derivedTie_additive :
    ∃ u : (Hz KAb).Hom (PicardStackDiagram.ofArrow J tM)
        ((fun K => (by
          change (PicardStackDiagram.ofArrow J _).Transition
          exact @quotientPicardRestriction _ _ J _ _ _ : (derivedPicardDiagram J K).Transition)) KAb)
        (quotientPicardRestriction J tM),
      (∀ z : C0, (u.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
      DerivedTie O AD u.toStrongTrans := by
  obtain ⟨G, chain, hAssign⟩ := derivedPicard_assignment J
  obtain ⟨E⟩ := scalarPicard_extensionExists J (ringCatSheaf O)
  have key := tieClause_additive (J := J)
    (e := Functor.objObjPreimageIso Qab Aim)
    (j1 := ((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
          (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD))
    (m := (goodTruncationArrowMapIso Wf Kr).hom) (K := RK)
    hAssign.1 hAssign.2.2.2.2.2.1 ⟨_, HEq.rfl⟩
    (truncComparison_exists HEq.rfl HEq.rfl HEq.rfl) (E.scalar Kr).isEquivalence
  obtain ⟨u, hu, hw⟩ := key
  refine ⟨u, hu, ?_⟩
  exact ⟨@G, @chain, hAssign, E, hw⟩

end Tie

end HodgeAtoms.Stack
