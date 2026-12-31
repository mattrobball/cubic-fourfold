module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_comparison_tie
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_inverse.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_truncated_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.transported_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.truncated_roof
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
open Pseudofunctor.CoGrothendieck (map)

/-- Apply the roof identity to endpoint inverses characterized at the two comparison squares. -/
theorem linearTruncatedRoof_of_inverses
    {C : Type 1} [Category.{1} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{1})
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    {A K L : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ}
    (s : A ⟶ K) (r : A ⟶ L) (hs : IsIso (DerivedCategory.Q.map s))
    {X D : Type*} [Category* X] [Category* D] {Q : X ⥤ D}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{1})}
    {G : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {c : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hag : IsDerivedPicardAssignment J T Q H h (@G) (@c))
    (Wc : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ ⥤ X)
    (i : goodTruncationArrow (SheafOfModules.{1} (ringCatSheaf O)) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow ≅ Wc ⋙ T)
    {M N : X} (g : Q.obj (Wc.obj K) ⟶ Q.obj M) (f : Q.obj M ⟶ Q.obj N)
    (k : Q.obj (Wc.obj L) ⟶ Q.obj N)
    (hsf : Q.map (Wc.map s) ≫ g ≫ f = Q.map (Wc.map r) ≫ k)
    (LP : StructureSheafLinearPicardStack J O (H M).diagram)
    (LQ : StructureSheafLinearPicardStack J O (H N).diagram) :
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let Z := goodTruncationArrow (SheafOfModules.{1} (ringCatSheaf O))
    let B := PicardStackDiagram.ofArrow J (W.mapArrow.obj (Z.obj K))
    let E := PicardStackDiagram.ofArrow J (W.mapArrow.obj (Z.obj L))
    let MD := (moduleQuotient_linearPicard O (Z.obj K).hom).choose
    let ME := (moduleQuotient_linearPicard O (Z.obj L).hom).choose
    ∀ (F : PicardStackMorphism (H M).diagram _
        (fun c => LP.monoidal c.as.unop) (fun c => MD.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => MD.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => MD.restrictionMonoidal f))
      (V : PicardStackMorphism (H N).diagram _
        (fun c => LQ.monoidal c.as.unop) (fun c => ME.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => ME.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => ME.restrictionMonoidal f)),
      (∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      (∀ c : C, (V.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility LP MD F →
      PicardStackScalarCompatibility LQ ME V →
      (∀ j : W.mapArrow.obj (Z.obj K) ≅ T.obj (Wc.obj K), j = i.app K →
        ∃ l : B.Hom (H (Wc.obj K)) (quotientPicardRestriction J _) (h _),
          HEq l (additiveQuotientPushforward J j.hom) ∧
          Nonempty (map l.toStrongTrans ⋙ map (@G _ M g).toStrongTrans ⋙ map F.toStrongTrans ≅ 𝟭 _)) →
      (∀ j : W.mapArrow.obj (Z.obj L) ≅ T.obj (Wc.obj L), j = i.app L →
        ∃ m : E.Hom (H (Wc.obj L)) (quotientPicardRestriction J _) (h _),
          HEq m (additiveQuotientPushforward J j.hom) ∧
          Nonempty (map m.toStrongTrans ⋙ map (@G _ N k).toStrongTrans ⋙ map V.toStrongTrans ≅ 𝟭 _)) →
      ∃ Y : PicardStackMorphism (H M).diagram (H N).diagram
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        Nonempty (PicardStackScalarCompatibility LP LQ Y) ∧
        Nonempty (map Y.toStrongTrans ≅ map (@G M N f).toStrongTrans) := by
  intro W Z B E MD ME F V hF hV kF kV hl hm
  obtain ⟨l,el,⟨hD⟩⟩ := hl _ rfl
  obtain ⟨m,em,⟨hT⟩⟩ := hm _ rfl
  exact linearTruncatedRoof O s r hs hag Wc i g f k hsf LP LQ F V hF hV kF kV l m el em hD hT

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
theorem linearDerivedRoof (BD : DerivedCategory.{1} ModR) (φ : AD ⟶ BD)
    {G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab)}
    {c : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L)}
    (hG : IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@c))
    (LP : StructureSheafLinearPicardStack J O (Hz KAb).diagram)
    (LQ : StructureSheafLinearPicardStack J O (Hz LAb).diagram) :
    let MD := (moduleQuotient_linearPicard O (Functor.obj trM Kr).hom).choose
    let ME := (moduleQuotient_linearPicard O (Functor.obj trM Lr).hom).choose
    ∀ (F : PicardStackMorphism (Hz KAb).diagram _
        (fun c => LP.monoidal c.as.unop) (fun c => MD.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => MD.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => MD.restrictionMonoidal f))
      (V : PicardStackMorphism (Hz LAb).diagram _
        (fun c => LQ.monoidal c.as.unop) (fun c => ME.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => ME.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => ME.restrictionMonoidal f)),
      (∀ c : C0, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      (∀ c : C0, (V.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility LP MD F →
      PicardStackScalarCompatibility LQ ME V →
      DerivedTie O AD F.toStrongTrans →
      DerivedTie O BD V.toStrongTrans →
      ∃ H : PicardStackMorphism (Hz KAb).diagram (Hz LAb).diagram
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        Nonempty (PicardStackScalarCompatibility LP LQ H) ∧
        Nonempty (map H.toStrongTrans ≅ map (@G KAb LAb ((Functor.objObjPreimageIso Qab Aim).hom ≫
      (Functor.mapDerivedCategory Wf).map φ ≫ (Functor.objObjPreimageIso Qab Bim).inv)).toStrongTrans) := by
  intro MD ME F V hF hV kF kV tF tV
  let W := Wf
  let Wc := (letI : Functor.PreservesZeroMorphisms Wf := inferInstance
    Functor.mapHomologicalComplex Wf (ComplexShape.up ℤ))
  let e := Functor.objObjPreimageIso Qmod AD
  let d := Functor.objObjPreimageIso Qmod BD
  let a := Functor.objObjPreimageIso Qab Aim
  let b := Functor.objObjPreimageIso Qab Bim
  obtain ⟨A,s,r,hs,_,_,hr⟩ := derivedPicardRoof_naturality W φ e d
  obtain ⟨i,hi⟩ := transportedTruncationComparison
    (z := @Preadditive.preadditiveHasZeroMorphisms _ _
      (@sheafIsAbelian C0 _ AddCommGrpCat.{1} _ _ J _).toPreadditive)
    (z' := (inferInstance : HasZeroMorphisms AbS)) W
  let g := ((W.mapDerivedCategoryFactors.app Kr).symm ≪≫ W.mapDerivedCategory.mapIso e).hom ≫ a.inv
  let k := ((W.mapDerivedCategoryFactors.app Lr).symm ≪≫ W.mapDerivedCategory.mapIso d).hom ≫ b.inv
  let f := a.hom ≫ W.mapDerivedCategory.map φ ≫ b.inv
  have hsf : (Qab).map (Wc.map s) ≫ g ≫ f = (Qab).map (Wc.map r) ≫ k := by
    dsimp only [g,k,f,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [Category.assoc] using! congrArg (fun x => x ≫ b.inv) hr
  refine linearTruncatedRoof_of_inverses O (K := Kr) (L := Lr) s r hs
    (H := Hz) (h := hz) (T := trA) (Q := Qab) (G := @G) (c := @c) hG
    (letI : Functor.PreservesZeroMorphisms Wf := inferInstance
     Functor.mapHomologicalComplex Wf (ComplexShape.up ℤ)) i (M := KAb) (N := LAb)
    ((((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
      (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD)).hom ≫
      (Functor.objObjPreimageIso Qab Aim).inv)
    f
    ((((Functor.mapDerivedCategoryFactors Wf).app Lr).symm ≪≫
      (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod BD)).hom ≫
      (Functor.objObjPreimageIso Qab Bim).inv)
    hsf LP LQ F V hF hV kF kV ?_ ?_
  · intro j hj
    exact derivedTie_inverse O AD hG F.toStrongTrans tF j ((heq_of_eq (congrArg Iso.hom hj)).trans (hi Kr))
  · intro j hj
    exact derivedTie_inverse O BD hG V.toStrongTrans tV j ((heq_of_eq (congrArg Iso.hom hj)).trans (hi Lr))

end Tie
end HodgeAtoms.Stack
