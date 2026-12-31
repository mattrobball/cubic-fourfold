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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition_alpha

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



/-- The module direct-image base-change mate along a chart arrow. -/
def thetaHbase (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) :
    SheafOfModules.overMap.{1} (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g) ⋙
        Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z') ≅
      Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z) ⋙
        SheafOfModules.overMap.{1} (ringCatSheaf (thetaR (F := F))) (thetaP.map g) := by
  letI : IsIso (thetaChartMap (site := site) hStk hX Z) := by
    exact (thetaChart (site := site) hStk hX Z).1
  letI : IsIso (thetaChartMap (site := site) hStk hX Z') := by
    exact (thetaChart (site := site) hStk hX Z').1
  simp only [thetaVZ_eq_dat]
  exact chartSliceModuleDirectImageBaseChangeIso (thetaVmap (site := site) hStk hX) (thetaP.map g) (thetaQ.map g)
    (thetaChartMap (site := site) hStk hX Z) (thetaChartMap (site := site) hStk hX Z') (thetaDat (site := site) hStk hX Z)
    (thetaDat (site := site) hStk hX Z') (thetaChartMap_natural hStk hX g)

/-- The etale base-change isomorphism along a chart arrow. -/
def thetaBetaEt (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) :
    (FiniteLocallyFreeSheaf.pullback ((thetaB.map g).left)).mapArrow ⋙
        (thetaPEt (site := site) hStk hX Z').mapArrow ≅
      (thetaPEt (site := site) hStk hX Z).mapArrow ⋙
        (SheafOfModules.overMap.{1} (ringCatSheaf (thetaR (F := F))) (thetaP.map g)).mapArrow := by
  simp only [thetaPEt_eq]
  exact thetaMapArrowIsoOfCompIso
    ((Functor.associator (FiniteLocallyFreeSheaf.pullback ((thetaB.map g).left))
        (thetaPFl (site := site) Z') (Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z'))).symm ≪≫
      Functor.isoWhiskerRight (thetaBetaFl (site := site) g)
        (Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z')) ≪≫
      Functor.associator (thetaPFl (site := site) Z)
        (SheafOfModules.overMap.{1} (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g))
        (Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z')) ≪≫
      Functor.isoWhiskerLeft (thetaPFl (site := site) Z)
        (thetaHbase (site := site) hStk hX g) ≪≫
      (Functor.associator (thetaPFl (site := site) Z)
        (Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z))
        (SheafOfModules.overMap.{1} (ringCatSheaf (thetaR (F := F))) (thetaP.map g))).symm)

/-- The transpose base-change isomorphism at a chart arrow. -/
def thetaBetaDual {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z)
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    (thetaPFl (site := site) Z').mapArrow.obj
        (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := thetaV Z')).map
          ((FiniteLocallyFreeSheaf.pullback ((thetaB.map g).left)).mapArrow.obj P).hom.op)) ≅
      (SheafOfModules.overMap.{1} (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g)).mapArrow.obj
        ((thetaPFl (site := site) Z).mapArrow.obj
          (Arrow.mk ((FiniteLocallyFreeSheaf.dualFunctor (X := thetaV Z)).map P.hom.op))) :=
  thetaBetaDualOf ((thetaB.map g).left) (thetaBetaFl g) P

/-- Left component formula for `thetaBetaDual`. -/
theorem thetaBetaDual_hom_left {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z)
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    (thetaBetaDual (site := site) g P).hom.left =
      (thetaPFl (site := site) Z').map
          (FiniteLocallyFreeSheaf.pullbackDualIso ((thetaB.map g).left) P.right).inv ≫
        (thetaBetaFl (site := site) g).hom.app (FiniteLocallyFreeSheaf.dual P.right) :=
  thetaBetaDualOf_hom_left _ _ P

/-- Right component formula for `thetaBetaDual`. -/
theorem thetaBetaDual_hom_right {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z)
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    (thetaBetaDual (site := site) g P).hom.right =
      (thetaPFl (site := site) Z').map
          (FiniteLocallyFreeSheaf.pullbackDualIso ((thetaB.map g).left) P.left).inv ≫
        (thetaBetaFl (site := site) g).hom.app (FiniteLocallyFreeSheaf.dual P.left) :=
  thetaBetaDualOf_hom_right _ _ P

/-- The ringed transition square along a chart arrow. -/
def thetaSq (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) :
    Sheaf.RingedToposMorphism.Iso
      ((sliceMapRingedMorphism thetaR (thetaP.map g)).comp (thetaVZ (site := site) hStk hX Z'))
      ((thetaVZ (site := site) hStk hX Z).comp (sliceMapRingedMorphism thetaT (thetaQ.map g))) := by
  letI : IsIso (thetaChartMap (site := site) hStk hX Z) := by
    exact (thetaChart (site := site) hStk hX Z).1
  letI : IsIso (thetaChartMap (site := site) hStk hX Z') := by
    exact (thetaChart (site := site) hStk hX Z').1
  simp only [thetaVZ_eq_dat]
  exact chartSliceTransitionSquare (thetaVmap (site := site) hStk hX) (thetaP.map g) (thetaQ.map g)
    (thetaChartMap (site := site) hStk hX Z) (thetaChartMap (site := site) hStk hX Z') (thetaDat (site := site) hStk hX Z)
    (thetaDat (site := site) hStk hX Z') (thetaChartMap_natural hStk hX g)

/-- The derived restriction composition isomorphism on the small etale site, in
localized derived categories. -/
def thetaCEtLoc {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) := by
  letI := thetaLocA (F := F)
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z))) := thetaLocEt Z
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z'))) := thetaLocEt Z'
  exact derivedSliceModuleRestrictionComp (ringCatSheaf (thetaR (F := F))) (thetaP.map g)

/-- The derived restriction composition isomorphism on the small etale site, in
standard derived categories. -/
def thetaCEtStd {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) := by
  letI := thetaLocA (F := F)
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaR (F := F))).over ((thetaP (F := F)).obj Z'))) :=
    HasDerivedCategory.standard _
  exact derivedSliceModuleRestrictionComp (ringCatSheaf (thetaR (F := F))) (thetaP.map g)

/-- The derived restriction composition isomorphism on the big flat site, in
localized derived categories. -/
def thetaCFlLoc {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) := by
  letI := thetaLocB (F := F) (site := site)
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaT (F := F) (site := site))).over ((thetaQ (F := F)).obj Z))) :=
    thetaLocFl (site := site) Z
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaT (F := F) (site := site))).over ((thetaQ (F := F)).obj Z'))) :=
    thetaLocFl (site := site) Z'
  exact derivedSliceModuleRestrictionComp (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g)

/-- The derived restriction composition isomorphism on the big flat site, in
standard derived categories. -/
def thetaCFlStd {Z Z' : thetaCharts (F := F)} (g : Z' ⟶ Z) := by
  letI : HasDerivedCategory (SheafOfModules.{1} (ringCatSheaf (thetaT (F := F) (site := site)))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaT (F := F) (site := site))).over ((thetaQ (F := F)).obj Z))) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules.{1}
      ((ringCatSheaf (thetaT (F := F) (site := site))).over ((thetaQ (F := F)).obj Z'))) :=
    HasDerivedCategory.standard _
  exact derivedSliceModuleRestrictionComp (ringCatSheaf (thetaT (F := F) (site := site))) (thetaQ.map g)

end HodgeAtoms.Stack
