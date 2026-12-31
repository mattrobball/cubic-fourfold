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
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.composite_cells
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

variable {X Z : StackInGroupoids.{0}} {W C : Scheme.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {proj : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor}
    {q : (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {D B : Type*} [Category* D] [Category* B]
    {F : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{1,2}}
    (e : F.CoGrothendieck ≌ B) (P : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{1,2})
    (j : X.toSchPseudofunctor.CoGrothendieck ⥤ B)
    (m : Z.toSchPseudofunctor.CoGrothendieck ⥤
      (totalStack (X := F) (e.functor.op.toPseudofunctor.comp P)).CoGrothendieck)
    (α : map π ⋙ j ⋙ e.inverse ≅ m ⋙ map (totalStackProj
      (X := F) (e.functor.op.toPseudofunctor.comp P)))
    (o : q ≫ π ≅ proj ≫ u)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the chart projection after changing sites. -/
theorem chartNativeBaseIso :
    let V := map q ⋙ m ⋙ totalStackComparison (e.functor.op.toPseudofunctor.comp P) ⋙
      coGrothendieckPrecomp e.functor P
    let E := j ⋙ e.inverse
    let b := fun w => e.functor.mapIso (α.symm.app ((map q).obj w) ≪≫
      E.mapIso (totalModificationComponent o w))
    ∀ {w v} (f : w ⟶ v), (V.map f).base ≫ (b v).hom =
      (b w).hom ≫ (E ⋙ e.functor).map ((map u).map ((map proj).map f)) := by
  intro V E b w v f
  have hassymm : ∀ x : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      (α.symm.app ((map q).obj x)).hom = α.inv.app ((map q).obj x) := fun _ => rfl
  have hcomp₁ : (map (q ≫ π)).map f = (map π).map ((map q).map f) := by
    have h := (Pseudofunctor.CoGrothendieck.mapCompIso q π).hom.naturality f
    rw [coGrothendieck_mapCompIso_hom_app, coGrothendieck_mapCompIso_hom_app] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  have hcomp₂ : (map (proj ≫ u)).map f = (map u).map ((map proj).map f) := by
    have h := (Pseudofunctor.CoGrothendieck.mapCompIso proj u).hom.naturality f
    rw [coGrothendieck_mapCompIso_hom_app, coGrothendieck_mapCompIso_hom_app] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  have hα : (m ⋙ map (totalStackProj (X := F) (e.functor.op.toPseudofunctor.comp P))).map
        ((map q).map f) ≫ α.inv.app ((map q).obj v) =
      α.inv.app ((map q).obj w) ≫ E.map ((map (q ≫ π)).map f) := by
    have h := α.inv.naturality ((map q).map f)
    have hF : (map π ⋙ j ⋙ e.inverse).map ((map q).map f) =
        E.map ((map π).map ((map q).map f)) := rfl
    rw [hF, ← hcomp₁] at h
    exact h
  have hb : ∀ x, (b x).hom = e.functor.map
      (α.inv.app ((map q).obj x) ≫ E.map (totalModificationComponent o x).hom) := by
    intro x
    show (e.functor.mapIso (α.symm.app ((map q).obj x) ≪≫
      E.mapIso (totalModificationComponent o x))).hom = _
    rw [Functor.mapIso_hom, Iso.trans_hom, Functor.mapIso_hom, hassymm x]
  have hV : (V.map f).base = e.functor.map
      ((m ⋙ map (totalStackProj (X := F) (e.functor.op.toPseudofunctor.comp P))).map
        ((map q).map f)) := by
    have hover : ((totalStackComparison (e.functor.op.toPseudofunctor.comp P)).map
          (m.map ((map q).map f))).base =
        (map (totalStackProj (X := F) (e.functor.op.toPseudofunctor.comp P))).map
          (m.map ((map q).map f)) := by
      have hsig := congrArg (fun H => (⟨⟨H.obj (m.obj ((map q).obj w)),
            H.obj (m.obj ((map q).obj v))⟩, H.map (m.map ((map q).map f))⟩ :
            Σ (p : F.CoGrothendieck × F.CoGrothendieck), p.1 ⟶ p.2))
        (totalStackComparison_over (e.functor.op.toPseudofunctor.comp P))
      exact eq_of_heq (Sigma.ext_iff.mp hsig).2
    have hbase : ((coGrothendieckPrecomp e.functor P).map
          ((totalStackComparison (e.functor.op.toPseudofunctor.comp P)).map
            (m.map ((map q).map f)))).base =
        e.functor.map
          ((totalStackComparison (e.functor.op.toPseudofunctor.comp P)).map
            (m.map ((map q).map f))).base := by
      rw [coGrothendieckPrecomp_map]
    calc (V.map f).base
        = e.functor.map
            ((totalStackComparison (e.functor.op.toPseudofunctor.comp P)).map
              (m.map ((map q).map f))).base := hbase
      _ = e.functor.map ((map (totalStackProj (X := F)
              (e.functor.op.toPseudofunctor.comp P))).map
            (m.map ((map q).map f))) := congrArg e.functor.map hover
      _ = e.functor.map
            ((m ⋙ map (totalStackProj (X := F)
              (e.functor.op.toPseudofunctor.comp P))).map
              ((map q).map f)) := rfl
  have hin : (m ⋙ map (totalStackProj (X := F) (e.functor.op.toPseudofunctor.comp P))).map
        ((map q).map f) ≫ α.inv.app ((map q).obj v) ≫
        E.map (totalModificationComponent o v).hom =
      α.inv.app ((map q).obj w) ≫ E.map (totalModificationComponent o w).hom ≫
        E.map ((map u).map ((map proj).map f)) := by
    calc (m ⋙ map (totalStackProj (X := F) (e.functor.op.toPseudofunctor.comp P))).map
          ((map q).map f) ≫ α.inv.app ((map q).obj v) ≫
          E.map (totalModificationComponent o v).hom
        = α.inv.app ((map q).obj w) ≫ E.map ((map (q ≫ π)).map f) ≫
          E.map (totalModificationComponent o v).hom := by
          rw [← Category.assoc, hα, Category.assoc]
      _ = α.inv.app ((map q).obj w) ≫
          (E.map (totalModificationComponent o w).hom ≫
            E.map ((map (proj ≫ u)).map f)) := by
          rw [← E.map_comp, totalModificationComponent_naturality o f, E.map_comp]
      _ = α.inv.app ((map q).obj w) ≫ E.map (totalModificationComponent o w).hom ≫
          E.map ((map u).map ((map proj).map f)) := by
          rw [hcomp₂]
  rw [hV, hb v, hb w]
  have hcompE : (E ⋙ e.functor).map ((map u).map ((map proj).map f)) =
      e.functor.map (E.map ((map u).map ((map proj).map f))) := rfl
  rw [hcompE, ← e.functor.map_comp, ← e.functor.map_comp]
  apply congrArg e.functor.map
  simp only [Category.assoc]
  exact hin

end HodgeAtoms
