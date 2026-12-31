module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.linear_flat_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison_main
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.module_truncation_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.truncated_roof
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_module_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_roof
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Lift a roof represented by the localized assignment through its
compatible module presentations. -/
theorem linearTruncatedRoof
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
      ∀ (l : B.Hom (H (Wc.obj K)) (quotientPicardRestriction J _) (h _))
        (m : E.Hom (H (Wc.obj L)) (quotientPicardRestriction J _) (h _)),
      HEq l (additiveQuotientPushforward J (i.app K).hom) →
      HEq m (additiveQuotientPushforward J (i.app L).hom) →
      (map l.toStrongTrans ⋙ map (@G _ M g).toStrongTrans ⋙ map F.toStrongTrans ≅ 𝟭 _) →
      (map m.toStrongTrans ⋙ map (@G _ N k).toStrongTrans ⋙ map V.toStrongTrans ≅ 𝟭 _) →
      ∃ Y : PicardStackMorphism (H M).diagram (H N).diagram
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        Nonempty (PicardStackScalarCompatibility LP LQ Y) ∧
        Nonempty (map Y.toStrongTrans ≅ map (@G M N f).toStrongTrans) := by
  intro W Z B E MD ME F V hF hV kF kV l m hl hm hD hT
  refine linearModuleRoof O s r hs LP LQ F V hF hV kF kV
    (map l.toStrongTrans ⋙ map (@G _ M g).toStrongTrans)
    (map m.toStrongTrans ⋙ map (@G _ N k).toStrongTrans)
    (map (@G M N f).toStrongTrans) hD hT ?_
  intro p q hp hq
  exact truncatedDualRoof J hag (M := M) (N := N)
    (Wc.map s) (Wc.map r) g f k hsf
    (W.mapArrow.map (Z.map s)) (W.mapArrow.map (Z.map r))
    (i.app A) (i.app K) (i.app L) (i.hom.naturality s) (i.hom.naturality r)
    (p := p) (q := q) (l := l) (m := m) hp hq hl hm

end HodgeAtoms.Stack
