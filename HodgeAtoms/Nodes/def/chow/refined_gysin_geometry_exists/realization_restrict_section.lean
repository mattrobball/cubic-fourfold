module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization.api
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A section represented by z on the original chart realizes as the pullback
of z on every étale scheme over that chart. -/
theorem stackFLF_chartRealizationIso_hom_restrict {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier src.object)) :
    let j := etaleChartInitElem src
    let u := etaleElemToCoGroth src.object j
    let k := schemeChartToBase T (ofPresheafHom src.chart.hom.hom)
    ∀ z : Γ((M.pullback u).obj, ⊤),
      ((M.pullbackIso u).hom.app (op (Over.mk (𝟙 u)))).hom (s.1 j) =
        Scheme.Hom.pullbackSections (𝟙 src.U) (M.pullback u).obj ⊤ z →
      (stackFLF_chartRealizationIso hY M src).hom.val.app (op T)
        (show ((relativeChartRestriction src.object).obj
          ((SheafOfModules.restrictScalars
            (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
            (stackFiniteLocallyFree_toEtale M))).val.obj (op T) from
          (stackFiniteLocallyFree_toEtale M).val.map (sliceChartArrow hY src.object T.object).op
            (stackFiniteLocallyFree_toEtaleSection M (op src.object) s)) =
        ULift.up (k.pullbackSections (M.pullback u).obj ⊤ z) := by
  intro j u k z hz
  let r := sliceChartArrow hY src.object T.object
  let t := etaleChartInitElem T
  let γ := chartTestArrow hY src T
  let s' := (stackFiniteLocallyFree_etalePresheaf M.carrier).map r.op s
  have hs : s'.1 t = M.carrier.val.presheaf.map γ.op (s.1 j) := by
    obtain ⟨e,_,he⟩ := chartTestArrow_def hY src T
    change M.carrier.val.presheaf.map (etaleSiteHomToCoGroth r t).op
      (s.1 ((NatTrans.mapElements r.φ.hom).obj t)) = _
    have hs' := s.2 e
    change M.carrier.val.presheaf.map (etaleElemHomToCoGroth src.object e).op
        (s.1 j) = s.1 ((NatTrans.mapElements r.φ.hom).obj t) at hs'
    unfold γ
    rw [← hs', he, op_comp]
    exact (ConcreteCategory.congr_hom (M.carrier.val.presheaf.map_comp _ _) _).symm
  have hh := stackFLF_chartRealizationIso_hom_toEtaleSection hY M src T s'
  have ee := stackFiniteLocallyFree_toEtaleSection_naturality M r.op s
  refine (congrArg (fun x => (stackFLF_chartRealizationIso hY M src).hom.val.app (op T) x) ee.symm).trans
    (hh.trans ?_)
  apply ULift.ext
  let δ : Over.mk γ ⟶ Over.mk (𝟙 u) := Over.homMk γ (Category.comp_id _)
  let i : Over.mk k ⟶ Over.mk γ.base := Over.homMk (𝟙 T.U) (by
    change 𝟙 T.U ≫ (chartTestArrow hY src T).base = schemeChartToBase T (ofPresheafHom src.chart.hom.hom)
    rw [chartTestArrow_base, Category.id_comp, Category.id_comp])
  let q := (Over.post (Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor)).map δ
  have hnat := PresheafOfModules.naturality_apply (M.pullbackIso u).hom δ.op (s.1 j)
  have eq : ((M.pullbackIso u).hom.app (op (Over.mk γ))).hom (s'.1 t) =
      Scheme.Modules.bigSectionsRestrict (M.pullback u).obj q
        (Scheme.Hom.pullbackSections (𝟙 src.U) (M.pullback u).obj ⊤ z) := by
    rw [hs, ← hz]
    exact hnat
  refine (congrArg (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj i) eq).trans ?_
  refine (Scheme.Modules.bigSectionsRestrict_comp (M.pullback u).obj i q (Scheme.Hom.pullbackSections (𝟙 src.U) (M.pullback u).obj ⊤ z)).symm.trans ?_
  have h := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE (M.pullback u).obj
    (show Over.mk k ⟶ Over.mk (𝟙 src.U) from i ≫ q) ⊤ le_top le_top z
  erw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_top] at h
  exact h

end HodgeAtoms.Stack
