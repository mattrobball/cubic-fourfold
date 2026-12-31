module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_endpoint
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

open Pseudofunctor.CoGrothendieck (map)

universe vd

/-- Cancel the specified endpoints and identify the pushforward with the canonical one. -/
theorem tieClause_inverse {C : Type 1} [Category.{1} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X D : Type*} [Category* X] [Category.{vd} D] {Q : X ⥤ D}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{1})}
    {G G' : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {c c' : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hG : IsDerivedPicardAssignment J T Q H h (@G) (@c))
    (hG' : IsDerivedPicardAssignment J T Q H h (@G') (@c'))
    (hρ : ∀ {K L : X} (f : Q.obj K ⟶ Q.obj L),
      ∃ (P : X) (α : P ⟶ K) (ψ : P ⟶ L), IsIso (Q.map α) ∧ Q.map α ≫ f = Q.map ψ)
    {K L : X} {A : D} {e : Q.obj L ≅ A}
    {j₀ : Q.obj K ≅ A} {μ : Type 1} {m : μ}
    {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    {D' : PicardStackDiagram Cᵒᵖ} {hD' : D'.Transition}
    {η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t)}
    (he : PicardStackDiagram.IsEquivalence η)
    {w : (H L).diagram ⟶ abelianQuotientStack J t.left t.right t.hom}
    (ht : TieClause J T.obj (@G) K L e j₀ m η w)
    (i : t ≅ T.obj K) (hi : HEq i.hom m) :
    ∃ l : (PicardStackDiagram.ofArrow J t).Hom (H K) (quotientPicardRestriction J _) (h K),
      HEq l (additiveQuotientPushforward J i.hom) ∧
      Nonempty (map l.toStrongTrans ⋙ map (@G' K L (j₀.hom ≫ e.inv)).toStrongTrans ⋙ map w ≅
        𝟭 (PicardStackDiagram.ofArrow J t).diagram.CoGrothendieck) := by
  obtain ⟨j',sq,k,l,hj,hs,hk,hl,hend⟩ :=
    linearEndpointCancellation J hG hG' hρ he ht
  have hj' : j' = j₀ := eq_of_heq hj
  have hs' : sq = i.hom := eq_of_heq (hs.trans hi.symm)
  subst sq
  subst j'
  exact ⟨l, hl.trans (heq_of_eq (additiveQuotientPushforward_unique J hk
    (additiveQuotientPushforward_spec J i.hom))), hend⟩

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

attribute [local irreducible] Functor.objPreimage goodTruncationArrow transportComplexZero in
set_option cleanup.letToHave false in
/-- Invert the total functor of a derived comparison using the chosen
assignment and the canonical truncation square. -/
theorem derivedTie_inverse
    {G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab)}
    {c : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L)}
    (hG : IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@c))
    (w : (Hz KAb).diagram ⟶ abelianQuotientStack J (tM).left (tM).right (tM).hom)
    (ht : DerivedTie O AD w)
    (i : tM ≅ (trA).obj RK)
    (hi : HEq i.hom (goodTruncationArrowMapIso Wf Kr).hom) :
    let j := ((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
          (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD)
    let g := j.hom ≫ (Functor.objObjPreimageIso Qab Aim).inv
    ∃ l : (PicardStackDiagram.ofArrow J tM).Hom (Hz RK)
        (quotientPicardRestriction J _) (hz RK),
      HEq l (additiveQuotientPushforward J i.hom) ∧
      Nonempty (map l.toStrongTrans ⋙ map (@G RK KAb g).toStrongTrans ⋙ map w ≅
        𝟭 (PicardStackDiagram.ofArrow J tM).diagram.CoGrothendieck) := by
  intro j g
  obtain ⟨G₀,c₀,h₀,E,hE⟩ := ht
  have hρ : ∀ {K L} (f : (Qab).obj K ⟶ (Qab).obj L),
      ∃ (P : _) (s : P ⟶ K) (r : P ⟶ L), IsIso ((Qab).map s) ∧
        (Qab).map s ≫ f = (Qab).map r := by
    intro K L f
    obtain ⟨P,s,hs,r,hr⟩ := DerivedCategory.right_fac (C := AbS) f
    let : IsIso ((Qab).map s) := hs
    refine ⟨P,s,r,hs,?_⟩
    rw [hr]
    exact IsIso.hom_inv_id_assoc _ _
  have result := tieClause_inverse J h₀ hG hρ (E.scalar Kr).isEquivalence hE i hi
  exact result

end Tie
end HodgeAtoms.Stack
