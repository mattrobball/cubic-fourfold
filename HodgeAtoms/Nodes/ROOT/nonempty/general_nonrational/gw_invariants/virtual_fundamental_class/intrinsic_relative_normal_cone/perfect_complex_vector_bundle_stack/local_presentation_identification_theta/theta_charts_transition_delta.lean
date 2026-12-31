module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_square1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_beta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_module_restriction_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition_rest

public noncomputable section

set_option backward.isDefEq.respectTransparency false


open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}




/-- The transition isomorphism between slice derived duals along a chart arrow. -/
def thetaDelta (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) :
    letI := thetaLocEt Z
    letI := thetaLocEt Z'
    letI := thetaLocFl (site := site) Z
    letI := thetaLocFl (site := site) Z'
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z))) :=
      thetaLocEt Z
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z'))) :=
      thetaLocEt Z'
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (thetaT (F := F) (site := site))).over
          ((thetaQ (F := F)).obj Z))) :=
      thetaLocFl (site := site) Z
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (thetaT (F := F) (site := site))).over
          ((thetaQ (F := F)).obj Z'))) :=
      thetaLocFl (site := site) Z'
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaR (F := F))) ((thetaP (F := F)).obj Z)).2 (thetaP.map g) |>.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaR (F := F))) ((thetaP (F := F)).obj Z)).2 (thetaP.map g) |>.2
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaT (F := F) (site := site))) ((thetaQ (F := F)).obj Z)).2 (thetaQ.map g) |>.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf (thetaT (F := F) (site := site))) ((thetaQ (F := F)).obj Z)).2 (thetaQ.map g) |>.2
    letI : (SheafOfModules.overMap.{1} (ringCatSheaf (thetaR (F := F))) (thetaP.map g)).Additive :=
      { map_add := by intros; rfl }
    letI : (SheafOfModules.overMap.{1} (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g)).Additive :=
      { map_add := by intros; rfl }
    thetaDslice (site := site) hStk hX Z ⋙
        (SheafOfModules.overMap.{1} (ringCatSheaf (thetaT (F := F) (site := site)))
          (thetaQ.map g)).mapDerivedCategory ≅
      (SheafOfModules.overMap.{1} (ringCatSheaf (thetaR (F := F)))
        (thetaP.map g)).mapDerivedCategory.op ⋙
        thetaDslice (site := site) hStk hX Z' := by
  letI := thetaLocEt Z
  letI := thetaLocEt Z'
  letI := thetaLocFl (site := site) Z
  letI := thetaLocFl (site := site) Z'
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z))) :=
    thetaLocEt Z
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z'))) :=
    thetaLocEt Z'
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (thetaT (F := F) (site := site))).over
        ((thetaQ (F := F)).obj Z))) :=
    thetaLocFl (site := site) Z
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (thetaT (F := F) (site := site))).over
        ((thetaQ (F := F)).obj Z'))) :=
    thetaLocFl (site := site) Z'
  simp only [thetaDslice_eq]
  exact chartSliceDeltaLoc (thetaP.map g) (thetaQ.map g) thetaR thetaT
    (thetaVZ (site := site) hStk hX Z) (thetaVZ (site := site) hStk hX Z') (thetaSq hStk hX g)

end HodgeAtoms.Stack
