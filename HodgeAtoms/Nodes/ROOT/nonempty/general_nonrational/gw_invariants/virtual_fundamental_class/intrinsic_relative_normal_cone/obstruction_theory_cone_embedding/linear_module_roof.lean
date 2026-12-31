module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.linear_flat_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison_main
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.module_truncation_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_roof_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_roof
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Lift a total-category roof identity between module truncations to a
scalar-compatible map between the given presentations. -/
theorem linearModuleRoof
    {C : Type 1} [Category.{1} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{1})
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    {A K L : CochainComplex (SheafOfModules.{1} (ringCatSheaf O)) ℤ}
    (s : A ⟶ K) (r : A ⟶ L) (hs : IsIso (DerivedCategory.Q.map s))
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{1,2}}
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q) :
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let Z := goodTruncationArrow (SheafOfModules.{1} (ringCatSheaf O))
    let R := PicardStackDiagram.ofArrow J (W.mapArrow.obj (Z.obj A))
    let B := PicardStackDiagram.ofArrow J (W.mapArrow.obj (Z.obj K))
    let E := PicardStackDiagram.ofArrow J (W.mapArrow.obj (Z.obj L))
    let MD := (moduleQuotient_linearPicard O (Z.obj K).hom).choose
    let ME := (moduleQuotient_linearPicard O (Z.obj L).hom).choose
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
      ∀ (D : B.diagram.CoGrothendieck ⥤ P.CoGrothendieck)
        (T : E.diagram.CoGrothendieck ⥤ Q.CoGrothendieck)
        (α : P.CoGrothendieck ⥤ Q.CoGrothendieck),
      (D ⋙ map F.toStrongTrans ≅ 𝟭 _) →
      (T ⋙ map G.toStrongTrans ≅ 𝟭 _) →
      (∀ (p : R.Hom B (quotientPicardRestriction J _) (quotientPicardRestriction J _))
        (q : R.Hom E (quotientPicardRestriction J _) (quotientPicardRestriction J _)),
        IsAdditiveQuotientPushforward J (W.mapArrow.map (Z.map s)) p →
        IsAdditiveQuotientPushforward J (W.mapArrow.map (Z.map r)) q →
        Nonempty (map p.toStrongTrans ⋙ D ⋙ α ≅ map q.toStrongTrans ⋙ T)) →
      ∃ H : PicardStackMorphism P Q
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        Nonempty (PicardStackScalarCompatibility LP LQ H) ∧ Nonempty (map H.toStrongTrans ≅ α) := by
  intro W Z R B E MD ME F G hF hG kF kG D T α hD hT h
  have compat (d : Arrow (SheafOfModules.{1} (ringCatSheaf O))) : QuotientLinearScalarCompatibility O d.hom
      (moduleQuotient_linearPicard O d.hom).choose := by
    rw [(moduleQuotient_linearPicard O d.hom).choose_spec.1]
    exact quotientPicardLinear_compatibility O _
  obtain ⟨U,hU,⟨kU⟩,p,hp,ep⟩ := normalModulePushforward O (Z.map s)
    (fun g hg => moduleTruncationPushforward_isEquivalence (ringCatSheaf O) s hs g hg)
  obtain ⟨V,⟨kV⟩,q,hq,eq⟩ := exists_scalarCompatible_pushforward_of_moduleArrowHom O
    (Z.map r) _ _ (compat _) (compat _)
  refine linearRoofComposite LP LQ MD ME _ F G U V kF kG kU kV hF hG hU D T α hD hT ?_
  rw [ep, eq]
  exact (h p q hp hq).some

end HodgeAtoms.Stack
