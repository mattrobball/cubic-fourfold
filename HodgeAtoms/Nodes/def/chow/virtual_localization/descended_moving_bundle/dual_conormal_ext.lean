module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_chart_eval

import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHom
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


theorem dual_conormal_ext {U T : Scheme.{u}} {i : U ⟶ T} [AlgebraicGeometry.IsClosedImmersion i]
    {g : U ⟶ U} (hg : g = 𝟙 U) (sq : IsPullback i g (𝟙 T) i) (ha : IsAffine T)
    {E E' : FiniteLocallyFreeSheaf U}
    (e : (Scheme.Modules.pullback g).obj E.dual.obj ≅ E'.dual.obj)
    (f : E'.dual.obj ⟶ i.conormal.obj) (q : E.dual.obj ⟶ i.conormal.obj)
    (test : ∀ z : Γ(E.dual.obj, ⊤),
      f.app ⊤ (e.hom.app ⊤ (g.pullbackSections E.dual.obj ⊤ z)) = q.app ⊤ z) :
    f = e.inv ≫ (Scheme.Modules.pullback g).map q ≫ conormalCartesianMap sq := by
  subst g
  have hU : IsAffine U := isAffine_of_isAffineHom i
  have hI := conormalSheaf_isQuasicoherent i
  have hE : E.dual.obj.IsQuasicoherent := by infer_instance
  have hEid : ((𝟭 U.Modules).obj E.dual.obj).IsQuasicoherent := hE
  have he := conormalCartesianMap_isIso_of_flat sq
  have hcart : conormalCartesianMap sq = (Scheme.Modules.pullbackId U).hom.app i.conormal.obj := by
    have sq' : IsPullback i (𝟙 U) (𝟙 T ≫ 𝟙 T) i := by rw [Category.id_comp]; exact sq
    have hc := conormalCartesianMap_pullback_addCompose sq sq' sq (Category.comp_id (𝟙 U))
    rw [← Category.assoc, Scheme.Modules.pullbackComp_id_hom] at hc
    have eq : conormalCartesianMap sq = conormalCartesianMap sq' := by
      simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
        NatTrans.id_app, Category.id_comp]
    rw [← eq] at hc
    exact modules_pullback_map_injective_of_isIso (𝟙 U)
      ((cancel_mono (conormalCartesianMap sq)).mp hc.symm)
  rw [hcart, (Scheme.Modules.pullbackId U).hom.naturality q]
  apply (Iso.eq_inv_comp _).mpr
  apply (Iso.inv_comp_eq ((Scheme.Modules.pullbackId U).app E.dual.obj)).mp
  refine Stacks.AlgebraicGeometry.ModuleLimits.hom_ext_of_app_top (fun z => ?_)
  have hz : ((Scheme.Modules.pullbackId U).inv.app E.dual.obj).app ⊤ z =
      Scheme.Hom.pullbackSections (𝟙 U) E.dual.obj ⊤ z := by
    have h := Scheme.Hom.pullbackSections_id E.dual.obj ⊤ z
    exact (congrArg (fun t => ((Scheme.Modules.pullbackId U).inv.app E.dual.obj).app ⊤ t)
      h.symm).trans (congrArg (fun k => Scheme.Modules.Hom.app k ⊤
        (Scheme.Hom.pullbackSections (𝟙 U) E.dual.obj ⊤ z))
          ((Scheme.Modules.pullbackId U).app E.dual.obj).hom_inv_id)
  exact (congrArg (fun t => f.app ⊤ (e.hom.app ⊤ t)) hz).trans (test z)

end HodgeAtoms
