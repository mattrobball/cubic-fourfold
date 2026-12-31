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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph_surj_conormal

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.class_on_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth.pullback_sections_closed
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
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


theorem affine_conormal_lift {X Y : Scheme.{u}} (i : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion i] [IsAffine Y] (z : Γ(i.conormal.obj, ⊤)) :
    ∃ σ : Γ(i.ker.sheaf, ⊤), z = Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
      (i.pullbackSections i.ker.sheaf ⊤ σ) := by
  let e := i.conormalObjIsoPullbackKer
  obtain ⟨σ, hσ⟩ := surjective_pullbackSectionsLE_top_of_isClosedImmersion i i.ker.sheaf
    (Scheme.Modules.Hom.app e.hom ⊤ z)
  refine ⟨σ, ?_⟩
  rw [Scheme.Hom.pullbackSectionsLE_top] at hσ
  rw [hσ]
  exact (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ z) e.hom_inv_id).symm

theorem conormal_class_detects {P Z : StackInGroupoids.{u}} {j : StackInGroupoids.Hom P Z}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (hj : Stack.IsClosedImmersion j)
    (c : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ))
    (hc : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap]
    (ha : IsAffine c.target.U) :
    ∃ R : Γ(c.schemeMap.conormal.obj, ⊤) → (dmConormalModule j hZ hP).val.obj (op c.source.object),
      Function.Injective R ∧ ∀ z, ∃ (σ : Γ(c.schemeMap.ker.sheaf, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op c.source.object)),
        z = Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
            (Scheme.Hom.pullbackSections c.schemeMap c.schemeMap.ker.sheaf ⊤ σ) ∧
        dmConormalKernelInclusion j hZ hP c.source.object w =
          dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP c.square)
            (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) ∧
        dmConormalClass j hZ hP c.source.object w = R z := by
  have lift : ∀ σ : Γ(c.schemeMap.ker.sheaf, ⊤),
      ∃ w : (cotangentKernelInSourceRing.{u + 1}
        (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op c.source.object),
      dmConormalKernelInclusion j hZ hP c.source.object w =
        dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP c.square)
          (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) := by
    intro σ
    have hb : c.schemeMap.appTop (c.schemeMap.ker.sheafι.app ⊤ σ) = 0 :=
      (Scheme.Hom.mem_ker_sections_iff c.schemeMap).mp (c.schemeMap.ker.sheafι_app_mem ⊤ σ)
    obtain ⟨m, hm, hk⟩ := dmConormalKernelInclusion_spec j hZ hP
    have h0 : (inducedEtaleRingedToposMorphism j hZ hP).structureMap.hom.app (op c.source.object)
        (dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP c.square)
          (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ))) = 0 := by
      rw [dmConormalPulledBackFunction_def]
      refine (dmStructureMap_chartFunction j hZ hP c.source c.target c.square _).trans ?_
      change dmChartFunction c.source (c.schemeMap.appTop (c.schemeMap.ker.sheafι.app ⊤ σ)) = 0
      obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv (Z := P) c.source
      rw [hb, hρ, map_zero]
    obtain ⟨w, hw⟩ := (hk (op c.source.object)).2.2 _ h0
    exact ⟨w, (hm _ w).symm.trans hw⟩
  choose σ hσ using affine_conormal_lift c.schemeMap
  choose w hw using lift
  let R := fun z => dmConormalClass j hZ hP c.source.object (w (σ z))
  refine ⟨R, ?_, fun z => ⟨σ z, w (σ z), hσ z, hw (σ z), rfl⟩⟩
  obtain ⟨e, he, -⟩ := existsUnique_isDmConormalChartComparison hj c hc
  let T : c.site := openChartObj c.source.object.V c.source.U c.source.chart ⊤
  let v := sliceChartArrow hP c.source.object T.object
  let φ := fun z => e.hom.val.app (op T) ((dmConormalModule j hZ hP).val.map v.op z)
  have key : ∀ z, φ (R z) = ULift.up
      ((dmChartMap c T).pullbackSections c.schemeMap.conormal.obj ⊤ z) := by
    intro z
    exact (he.app_dmConormalClass c T (σ z) (w (σ z)) (hw (σ z))).trans
      (congrArg (fun s => ULift.up ((dmChartMap c T).pullbackSections c.schemeMap.conormal.obj ⊤ s))
        (hσ z).symm)
  have inj : Function.Injective ((dmChartMap c T).pullbackSections c.schemeMap.conormal.obj ⊤) := by
    have hf : dmChartMap c T = (⊤ : c.source.U.Opens).ι :=
      schemeChartToBase_openChartObj c.source.object.V c.source.U c.source.chart ⊤
    rw [hf]
    intro z z' hz
    apply (Scheme.Modules.bijective_pullbackSectionsLE_ι c.schemeMap.conormal.obj ⊤ ⊤ rfl).injective
    rw [Scheme.Hom.pullbackSectionsLE_top, Scheme.Hom.pullbackSectionsLE_top]
    exact hz
  intro x y h
  exact inj (congrArg ULift.down ((key x).symm.trans ((congrArg φ h).trans (key y))))

end HodgeAtoms
