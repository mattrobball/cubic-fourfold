module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.action_domain_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.total_morphism_comparison
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_lift_domain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_lift_restrict_action

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option cleanup.letToHave false in
theorem nativeLift_intertwiner_exists {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck) [bc.IsEquivalence]
    {N V : StackInGroupoids.{0}}
    {πN : StackInGroupoids.Hom N Y}
    {πV : StackInGroupoids.Hom V Y}
    (A : Cones.PointedContractingA1Action Y N πN p)
    (B : Cones.PointedContractingA1Action Y V πV p) :
    let R : Sheaf J CommRingCat.{1} := ⟨_, hR⟩
    ∀ {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1,2}}
      (a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
      (b : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Q).CoGrothendieck)
      (LP : StructureSheafLinearPicardStack J R P)
      (LQ : StructureSheafLinearPicardStack J R Q),
      ∀ (ca : IntrinsicConeActionComparisonMaps A LP bc a),
      ∀ (cb : IntrinsicConeActionComparisonMaps B LQ bc b),
      ∀ (M : PicardStackMorphism P Q
        (fun z => LP.monoidal z.as.unop) (fun z => LQ.monoidal z.as.unop)
        (fun z => LP.symmetric z.as.unop) (fun z => LQ.symmetric z.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f)),
      ∀ K : PicardStackScalarCompatibility LP LQ M,
      ∀ φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor,
      ∀ τ : Pseudofunctor.CoGrothendieck.map φ ⋙ b.functor ≅
        a.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans),
  ∃ actMod : (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
    A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s),
    nativeLiftIntertwines bc A B a b LP LQ ca cb M K φ τ actMod := by
  intro R P Q a b LP LQ ca cb M K φ τ
  let f := Pseudofunctor.CoGrothendieck.map (totalStackMorphism M.toStrongTrans)
  have hf := totalStackMorphism_comp_comparison M.toStrongTrans
  have hproj : f ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Q) =
      Pseudofunctor.CoGrothendieck.map (totalStackProj P) := by
    rw [← totalStackComparison_over Q, ← totalStackComparison_over P,
      ← Functor.assoc, show f ⋙ totalStackComparison Q = _ from hf,
      Functor.assoc, Pseudofunctor.CoGrothendieck.map_comp_forget]
  let ψ : map (φ ≫ πV) ⋙ bc ≅ map πN ⋙ bc :=
    Functor.isoWhiskerRight (mapCompIso φ πV) bc ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map φ) cb.projection ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight τ (map (totalStackProj Q)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft a.functor (eqToIso hproj) ≪≫ ca.projection.symm
  obtain ⟨σ, _⟩ := exists_strongTransIso_of_total_comp bc ψ
  obtain ⟨δ, hδ⟩ := nativeLift_domainIso bc A B a b LP LQ ca cb M φ τ σ
  let g := HodgeAtoms.actionDomainMapOfOver (πX := p) φ σ
  let r := (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj
  let d := map (scalarDomainMorphism (R := r) M.toStrongTrans)
  let β := (mapCompIso (nativeScalarAction LP) (totalStackMorphism M.toStrongTrans)).symm ≪≫
    coGrothendieckMapIso (totalStackEquivariance LP LQ M K) ≪≫
    mapCompIso (scalarDomainMorphism (R := r) M.toStrongTrans) (nativeScalarAction LQ)
  let θ : map (A.action ≫ φ) ⋙ b.functor ≅ map (g ≫ B.action) ⋙ b.functor :=
    Functor.isoWhiskerRight (mapCompIso A.action φ) b.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map A.action) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ca.action f ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ca.domain.functor β ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight δ (map (nativeScalarAction LQ)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (map g) cb.action.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapCompIso g B.action).symm b.functor
  obtain ⟨γ, hγ⟩ := exists_strongTransIso_of_total_comp b.functor θ
  exact nativeLift_restrictAction bc A B a b LP LQ ca cb M K φ τ σ δ hδ θ rfl γ hγ

end HodgeAtoms.Stack
