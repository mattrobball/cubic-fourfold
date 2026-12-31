module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.scalarRoof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison_main
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.doubleRoofQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_span.api
public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe u v w

set_option backward.isDefEq.respectTransparency false in
theorem chartSliceRoofSpan {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf O))] :
    let E := SheafOfModules.{w} (ringCatSheaf O)
    let forget := SheafOfModules.toSheaf (ringCatSheaf O)
    let Q (A : Arrow E) :=
      let d := forget.mapArrow.obj A
      abelianQuotientStack J d.left d.right d.hom
    let linear (A : Arrow E) := (moduleQuotient_linearPicard O A.hom).choose
    let morph (A B : Arrow E) := PicardStackMorphism (Q A) (Q B)
      (fun c => (linear A).monoidal c.as.unop) (fun c => (linear B).monoidal c.as.unop)
      (fun c => (linear A).symmetric c.as.unop) (fun c => (linear B).symmetric c.as.unop)
      (fun f => (linear A).restrictionMonoidal f) (fun f => (linear B).restrictionMonoidal f)
    let leg (A B : Arrow E) := (PicardStackDiagram.ofArrow J (forget.mapArrow.obj A)).Hom
      (PicardStackDiagram.ofArrow J (forget.mapArrow.obj B))
      (quotientPicardRestriction J _) (quotientPicardRestriction J _)
    ∀ {W A B : Arrow E} (l : W ⟶ A) (r : W ⟶ B),
      IsIso ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map l) →
      IsIso ((cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q).map r) →
      ∃ (F : morph A B) (g : leg W A) (h : leg W B),
        Nonempty (PicardStackScalarCompatibility (linear A) (linear B) F) ∧
        (∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
        IsAdditiveQuotientPushforward J (forget.mapArrow.map l) g ∧
        IsAdditiveQuotientPushforward J (forget.mapArrow.map r) h ∧
        let left : Q W ⟶ Q A := g.toStrongTrans
        let right : Q W ⟶ Q B := h.toStrongTrans
        Nonempty (left ≫ F.toStrongTrans ≅ right) := by
  intro E forget Q linear morph leg W A B l r hl hr
  have compat (X : Arrow E) : QuotientLinearScalarCompatibility O X.hom (linear X) := by
    show QuotientLinearScalarCompatibility O X.hom (moduleQuotient_linearPicard O X.hom).choose
    rw [(moduleQuotient_linearPicard O X.hom).choose_spec.1]
    exact quotientPicardLinear_compatibility O X.hom
  obtain ⟨F, ⟨KF⟩, g, hg, eg⟩ :=
    exists_scalarCompatible_pushforward_of_moduleArrowHom O l (linear W) (linear A) (compat W) (compat A)
  obtain ⟨G, ⟨KG⟩, h, hh, eh⟩ :=
    exists_scalarCompatible_pushforward_of_moduleArrowHom O r (linear W) (linear B) (compat W) (compat B)
  have eF (U : C) : (F.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence := by
    rw [eg, hg.app_eq U]
    exact double_pushforward_isEquivalence O l hl U
  have eG (U : C) : (G.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence := by
    rw [eh, hh.app_eq U]
    exact double_pushforward_isEquivalence O r hr U
  obtain ⟨H, hH, KH, ε, hε, -⟩ := PicardStackScalarCompatibility.exists_equivalence_of_span
    (linear A) (linear B) (linear W) F G eF eG KF KG
  refine ⟨H, g, h, KH, hH, hg, hh, ?_⟩
  dsimp only
  rw [← eg, ← eh]
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun c => @asIso _ _ _ _ (ε.app c) (hε c))
    (fun f => ε.naturality f)⟩

end HodgeAtoms.Stack.CotangentLocal
