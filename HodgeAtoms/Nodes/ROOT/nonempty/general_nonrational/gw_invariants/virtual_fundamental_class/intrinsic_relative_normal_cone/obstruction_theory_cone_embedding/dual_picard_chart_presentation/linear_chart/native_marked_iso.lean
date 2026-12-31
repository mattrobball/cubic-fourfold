module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_restricted_dual_arrow_linear

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.realized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison.api
public import TauCeti.CategoryTheory.Sites.Descent.Over

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.atlas_iso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_mark

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.yoneda_action

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_shared

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardConjugation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.terminal_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

open HodgeAtoms.Cones
set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open Pseudofunctor.CoGrothendieck (map)

variable {C : Scheme.{0}} {D : Type 1} [Category.{1} D]
    {J : GrothendieckTopology D} {O : Sheaf J CommRingCat.{1}}
    {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (V₁ V₂ : (schemeStack C).toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck)
/-- An isomorphism over the specified base at the identity point
extends to an isomorphism on all tests of the scheme. -/
theorem chartMarkedFunctorIso (hP : ∀ x : D, IsGroupoid (P.obj ⟨op x⟩))
    (T : (schemeStack C).toSchPseudofunctor.CoGrothendieck ⥤ D)
    (b₁ : ∀ w, (V₁.obj w).base ≅ T.obj w)
    (b₂ : ∀ w, (V₂.obj w).base ≅ T.obj w)
    (hb₁ : ∀ {w v} (f : w ⟶ v), (V₁.map f).base ≫ (b₁ v).hom = (b₁ w).hom ≫ T.map f)
    (hb₂ : ∀ {w v} (f : w ⟶ v), (V₂.map f).base ≫ (b₂ v).hom = (b₂ w).hom ≫ T.map f) :
    let v : (schemeStack C).toSchPseudofunctor.CoGrothendieck := ⟨C, ⟨⟨𝟙 C⟩⟩⟩
    ∀ k : V₁.obj v ≅ V₂.obj v, (b₁ v).hom = k.hom.base ≫ (b₂ v).hom →
    ∃ α : V₁ ≅ V₂, ∀ w, (b₁ w).hom = (α.hom.app w).base ≫ (b₂ w).hom := by
  intro v k hk
  have hp : ∀ {x y : P.CoGrothendieck} (f : x ⟶ y),
      (Pseudofunctor.CoGrothendieck.forget P).IsStronglyCartesian
        ((Pseudofunctor.CoGrothendieck.forget P).map f) f := by
    intro x y f
    have : IsGroupoid (P.obj ⟨op x.base⟩) := hP x.base
    have : IsIso f.fiber := IsGroupoid.all_isIso f.fiber
    have h := Pseudofunctor.CoGrothendieck.isStronglyCartesian_of_isIso_fiber f
    exact h
  have hb₁' : ∀ {w v} (f : w ⟶ v),
      (V₁ ⋙ Pseudofunctor.CoGrothendieck.forget P).map f ≫ (b₁ v).hom =
        (b₁ w).hom ≫ T.map f := by
    intro w v f
    exact hb₁ f
  have hb₂' : ∀ {w v} (f : w ⟶ v),
      (V₂ ⋙ Pseudofunctor.CoGrothendieck.forget P).map f ≫ (b₂ v).hom =
        (b₂ w).hom ≫ T.map f := by
    intro w v f
    exact hb₂ f
  set e₁ : V₁ ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ T :=
    NatIso.ofComponents b₁ hb₁' with he₁_def
  set e₂ : V₂ ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ T :=
    NatIso.ofComponents b₂ hb₂' with he₂_def
  set e : V₁ ⋙ Pseudofunctor.CoGrothendieck.forget P ≅
      V₂ ⋙ Pseudofunctor.CoGrothendieck.forget P := e₁.trans e₂.symm with he_def
  have he_hom : ∀ w, e.hom.app w = (b₁ w).hom ≫ (b₂ w).inv := by
    intro w
    have h1 := NatIso.ofComponents_hom_app
      (F := V₁ ⋙ Pseudofunctor.CoGrothendieck.forget P) (G := T) b₁ hb₁' w
    have h2 := NatIso.ofComponents_inv_app
      (F := V₂ ⋙ Pseudofunctor.CoGrothendieck.forget P) (G := T) b₂ hb₂' w
    show (NatIso.ofComponents b₁ hb₁' :
        V₁ ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ T).hom.app w ≫
        (NatIso.ofComponents b₂ hb₂' :
          V₂ ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ T).inv.app w = _
    exact (congrArg (fun g => g ≫ (NatIso.ofComponents b₂ hb₂' :
      V₂ ⋙ Pseudofunctor.CoGrothendieck.forget P ≅ T).inv.app w) h1).trans
      (congrArg (CategoryStruct.comp (b₁ w).hom) h2)
  have hk_terminal : (Pseudofunctor.CoGrothendieck.forget P).map k.hom =
      e.hom.app _ := by
    have h2 : (b₁ _).hom ≫ (b₂ _).inv = k.hom.base := by
      rw [hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [he_hom]
    exact h2.symm
  obtain ⟨α, _hαo, hα⟩ := Stack.chartIsoOfTerminal
    (Pseudofunctor.CoGrothendieck.forget P) hp e
    (Stack.nonempty_isTerminal_schemeStack_id C).some k.hom hk_terminal
  refine ⟨α, fun w => ?_⟩
  have hw : (α.hom.app w).base = (b₁ w).hom ≫ (b₂ w).inv := by
    have h3 := hα w
    rw [he_hom w] at h3
    exact h3
  rw [hw, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms
