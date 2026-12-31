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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.big_sections
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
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
/-- A natural ring identification on the tests of a scheme is unique
up to transport along an isomorphism of the underlying diagrams. -/
theorem chartMarkedCoefficients (α : V₁ ≅ V₂)
    (c₁ : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      Γ(w.base, ⊤) → O.obj.obj (op (V₁.obj w).base))
    (hc₁ : ∀ {w v : (schemeStack C).toSchPseudofunctor.CoGrothendieck} (f : w ⟶ v) (s : Γ(v.base, ⊤)),
      c₁ w (f.base.appTop s) = O.obj.map (V₁.map f).base.op (c₁ v s))
    (he₁ : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      ∃ e : Γ(w.base, ⊤) ≃+* O.obj.obj (op (V₁.obj w).base), ∀ s, e s = c₁ w s)
    (c₂ : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      Γ(w.base, ⊤) → O.obj.obj (op (V₂.obj w).base))
    (hc₂ : ∀ {w v : (schemeStack C).toSchPseudofunctor.CoGrothendieck} (f : w ⟶ v) (s : Γ(v.base, ⊤)),
      c₂ w (f.base.appTop s) = O.obj.map (V₂.map f).base.op (c₂ v s))
    (he₂ : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      ∃ e : Γ(w.base, ⊤) ≃+* O.obj.obj (op (V₂.obj w).base), ∀ s, e s = c₂ w s)
    : ∀ w s, c₁ w s = O.obj.map (α.hom.app w).base.op (c₂ w s) := by
  choose e1 he1s using he₁
  choose e2 he2s using he₂
  let E : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      Γ(w.base, ⊤) ≃+* Γ(w.base, ⊤) := fun w =>
    (e2 w).trans ((O.obj.mapIso ((Pseudofunctor.CoGrothendieck.forget P).mapIso
      (α.app w)).op).commRingCatIsoToRingEquiv.trans (e1 w).symm)
  have hE : ∀ (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck)
      (s : Γ(w.base, ⊤)),
      E w s = (e1 w).symm (O.obj.map (α.hom.app w).base.op (e2 w s)) := by
    intro w s
    change (e1 w).symm (((O.obj.mapIso
      ((Pseudofunctor.CoGrothendieck.forget P).mapIso
      (α.app w)).op).commRingCatIsoToRingEquiv) (e2 w s)) = _
    congr 1
  let EE : ∀ {T : Scheme.{0}}, (T ⟶ C) → (Γ(T, ⊤) ≃+* Γ(T, ⊤)) :=
    fun t => E ⟨_, ⟨⟨t⟩⟩⟩
  have hnat : ∀ {T U : Scheme.{0}} (t : T ⟶ C) (v : U ⟶ C) (f : U ⟶ T),
      f ≫ t = v → ∀ x : Γ(T, ⊤), EE v (f.appTop x) = f.appTop (EE t x) := by
    intro T U t v f hf x
    obtain ⟨φ, hφ⟩ := HodgeAtoms.Stack.exists_schemeStack_arrow v t f hf
    have h2 : e2 ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop x)
        = O.obj.map (V₂.map φ).base.op (e2 ⟨T, ⟨⟨t⟩⟩⟩ x) := by
      rw [he2s ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop x), he2s ⟨T, ⟨⟨t⟩⟩⟩ x, ← hφ]
      exact hc₂ φ x
    have keyt : e1 ⟨T, ⟨⟨t⟩⟩⟩ (EE t x)
        = O.obj.map (α.hom.app ⟨T, ⟨⟨t⟩⟩⟩).base.op (e2 ⟨T, ⟨⟨t⟩⟩⟩ x) := by
      rw [show EE t x = E ⟨T, ⟨⟨t⟩⟩⟩ x from rfl, hE]
      simp
    have h1 : e1 ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop (EE t x))
        = O.obj.map (V₁.map φ).base.op
          (O.obj.map (α.hom.app ⟨T, ⟨⟨t⟩⟩⟩).base.op (e2 ⟨T, ⟨⟨t⟩⟩⟩ x)) := by
      have step : e1 ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop (EE t x))
          = O.obj.map (V₁.map φ).base.op (e1 ⟨T, ⟨⟨t⟩⟩⟩ (EE t x)) := by
        rw [he1s ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop (EE t x)), he1s ⟨T, ⟨⟨t⟩⟩⟩ (EE t x), ← hφ]
        exact hc₁ φ (EE t x)
      rw [step, keyt]
    have keyv : e1 ⟨U, ⟨⟨v⟩⟩⟩ (EE v (f.appTop x))
        = O.obj.map (α.hom.app ⟨U, ⟨⟨v⟩⟩⟩).base.op
          (e2 ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop x)) := by
      rw [show EE v (f.appTop x) = E ⟨U, ⟨⟨v⟩⟩⟩ (f.appTop x) from rfl, hE]
      simp
    have hα : (V₁.map φ).base ≫ (α.hom.app ⟨T, ⟨⟨t⟩⟩⟩).base
        = (α.hom.app ⟨U, ⟨⟨v⟩⟩⟩).base ≫ (V₂.map φ).base :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base (α.hom.naturality φ)
    apply (e1 ⟨U, ⟨⟨v⟩⟩⟩).injective
    rw [keyv, h1, h2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
    have hmorph : (V₂.map φ).base.op ≫ (α.hom.app ⟨U, ⟨⟨v⟩⟩⟩).base.op
        = (α.hom.app ⟨T, ⟨⟨t⟩⟩⟩).base.op ≫ (V₁.map φ).base.op := by
      rw [← CategoryTheory.op_comp, ← CategoryTheory.op_comp, hα]
    rw [hmorph]
  rintro ⟨b, ⟨⟨t⟩⟩⟩ s
  have hfix : E ⟨b, ⟨⟨t⟩⟩⟩ s = s :=
    HodgeAtoms.Stack.bigSectionsEquiv_fixed EE hnat t s
  have h := congrArg (e1 ⟨b, ⟨⟨t⟩⟩⟩) hfix
  rw [hE ⟨b, ⟨⟨t⟩⟩⟩ s] at h
  simp only [RingEquiv.apply_symm_apply] at h
  rw [← he1s ⟨b, ⟨⟨t⟩⟩⟩ s, ← he2s ⟨b, ⟨⟨t⟩⟩⟩ s]
  exact h.symm

end HodgeAtoms
