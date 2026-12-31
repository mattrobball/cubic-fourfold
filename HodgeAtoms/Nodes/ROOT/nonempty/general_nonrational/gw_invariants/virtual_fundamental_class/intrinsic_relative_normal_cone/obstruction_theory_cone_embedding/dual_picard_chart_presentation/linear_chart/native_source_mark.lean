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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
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
/-- Transport a marked point through the chart lift in the two-fibre product. -/
theorem chartNativeMarkTransfer
    (w : (schemeStack C).toSchPseudofunctor.obj ⟨op C⟩)
    (r : Z.toSchPseudofunctor.obj ⟨op C⟩)
    (ξ : (π.app ⟨op C⟩).toFunctor.obj r ≅
      (u.app ⟨op C⟩).toFunctor.obj ((proj.app ⟨op C⟩).toFunctor.obj w))
    (h : (⟨r, (proj.app ⟨op C⟩).toFunctor.obj w, ξ⟩ :
      (TauCeti.Stack.twoFiberProduct.{1,0} π u).obj ⟨op C⟩) ≅
        ((TauCeti.Stack.twoFiberProduct.lift.{1,0} π u q proj o).app ⟨op C⟩).toFunctor.obj w) :
    let a := m ⋙ totalStackComparison (e.functor.op.toPseudofunctor.comp P) ⋙
      coGrothendieckPrecomp e.functor P
    let i := chartNativeProjectionComparison e P (map π) j m α
    let E := j ⋙ e.inverse
    let v : (schemeStack C).toSchPseudofunctor.CoGrothendieck := ⟨C,w⟩
    let b := e.functor.mapIso (α.symm.app ((map q).obj v) ≪≫
      E.mapIso (totalModificationComponent o v))
    ∀ {y : P.CoGrothendieck} (k : y ≅ a.obj ⟨C,r⟩),
      ∃ k' : y ≅ a.obj ((map q).obj v),
        k'.hom.base ≫ b.hom ≫ e.counitIso.hom.app (j.obj ((map u).obj ((map proj).obj v))) =
        k.hom.base ≫ i.inv.app ⟨C,r⟩ ≫
          j.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C).map ξ.hom) := by
  intro a i E v b y k
  have : IsIso h.hom.fst := inferInstance
  let l : (⟨C, r⟩ : Z.toSchPseudofunctor.CoGrothendieck) ≅ (map q).obj v :=
    (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor C).mapIso (asIso h.hom.fst)
  have hl_hom : l.hom =
      (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor C).map h.hom.fst := rfl
  have hk' : (k ≪≫ a.mapIso l).hom.base = k.hom.base ≫ (a.map l.hom).base := by
    rw [Iso.trans_hom, Functor.mapIso_hom]
    rfl
  have hstep2 : (map π).map l.hom ≫ (totalModificationComponent o v).hom =
      (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C).map ξ.hom := by
    rw [hl_hom, coGrothendieckMap_map_ι, totalModificationComponent_hom, ← Functor.map_comp]
    congr 1
    have hw := h.hom.w
    have hdiscrete : ∀ {x : (schemeStack W).toSchPseudofunctor.obj ⟨op C⟩} (f : x ⟶ x),
        f = 𝟙 x := by
      intro x f
      rcases x with ⟨⟨_⟩⟩
      rcases f with ⟨⟨_⟩⟩
      rfl
    have hsnd : h.hom.snd = 𝟙 ((proj.app ⟨op C⟩).toFunctor.obj w) := hdiscrete h.hom.snd
    rw [hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
    have hiso : (((TauCeti.Stack.twoFiberProduct.lift π u q proj o).app ⟨op C⟩).toFunctor.obj
        w).iso.hom = (o.hom.as.app ⟨op C⟩).toNatTrans.app w := rfl
    rwa [hiso] at hw
  have hi : ∀ x, i.inv.app x =
      e.functor.map (α.inv.app x) ≫ e.counitIso.hom.app ((map π ⋙ j).obj x) :=
    fun x => chartNativeProjectionComparison_inv_app e P (map π) j m α x
  have hb : b.hom = e.functor.map (α.inv.app ((map q).obj v)) ≫
      e.functor.map (E.map (totalModificationComponent o v).hom) := by
    simp [b]
  have hcou : e.functor.map (E.map (totalModificationComponent o v).hom) ≫
        e.counitIso.hom.app (j.obj ((map u).obj ((map proj).obj v))) =
      e.counitIso.hom.app ((map π ⋙ j).obj ((map q).obj v)) ≫
        j.map (totalModificationComponent o v).hom := by
    have hnat' := e.counitIso.hom.naturality (j.map (totalModificationComponent o v).hom)
    exact hnat'
  refine ⟨k ≪≫ a.mapIso l, ?_⟩
  calc (k ≪≫ a.mapIso l).hom.base ≫ b.hom ≫
        e.counitIso.hom.app (j.obj ((map u).obj ((map proj).obj v)))
      = k.hom.base ≫ ((a ⋙ Pseudofunctor.CoGrothendieck.forget P).map l.hom ≫
          i.inv.app ((map q).obj v)) ≫ j.map (totalModificationComponent o v).hom := by
        rw [hk', hb, hi]
        simp only [Category.assoc, Functor.comp_map, Pseudofunctor.CoGrothendieck.forget_map]
        rw [hcou]
    _ = k.hom.base ≫ (i.inv.app ⟨C, r⟩ ≫ (map π ⋙ j).map l.hom) ≫
          j.map (totalModificationComponent o v).hom := by
        exact congrArg (fun t => k.hom.base ≫ t ≫ j.map (totalModificationComponent o v).hom)
          (i.inv.naturality l.hom)
    _ = k.hom.base ≫ i.inv.app ⟨C, r⟩ ≫
          j.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor C).map ξ.hom) := by
        simp only [Category.assoc, Functor.comp_map, ← Functor.map_comp, hstep2]

end HodgeAtoms
