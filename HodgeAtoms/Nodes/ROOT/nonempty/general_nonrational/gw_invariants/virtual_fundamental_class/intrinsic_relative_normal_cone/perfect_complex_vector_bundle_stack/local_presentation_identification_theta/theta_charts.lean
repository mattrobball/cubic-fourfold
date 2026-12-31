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

/-- Charts for the slice extension, as in `local_presentation_identification_theta`. -/
abbrev thetaCharts : Type 1 :=
  InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
    (fun Z : SchemeChartEtaleObjectData (sliceExtension F) => Z.object)

/-- The big flat chart functor. -/
abbrev thetaQ : thetaCharts (F := F) ⥤ AsSmall.{1} F.CoGrothendieck :=
  schemeChartToBigFlat F ⋙ AsSmall.up

/-- The small etale chart functor. -/
abbrev thetaP : thetaCharts (F := F) ⥤ AlgebraicSpaceEtaleObject (sliceExtension F) :=
  inducedFunctor _

/-- The underlying scheme-chart functor to schemes over `S`. -/
abbrev thetaB : thetaCharts (F := F) ⥤ Over S :=
  thetaQ ⋙ (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F

/-- The underlying scheme of a chart. -/
abbrev thetaV (Z : thetaCharts (F := F)) : Scheme.{0} := ((thetaB).obj Z).left

/-- The small etale structure sheaf ring. -/
abbrev thetaR : Sheaf (etaleTopology (sliceExtension F)) CommRingCat.{1} :=
  structureSheafCommRing.{0} (sliceExtension F)

/-- The big flat structure sheaf ring. -/
abbrev thetaT : Sheaf
    ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
    CommRingCat.{1} :=
  site.structureSheafAsSmall.{0, 1, 1}

/-- The slice ring over a chart on the small etale site. -/
abbrev thetaREt (Z : thetaCharts (F := F)) :
    Sheaf ((etaleTopology (sliceExtension F)).over ((thetaP (F := F)).obj Z)) CommRingCat.{1} :=
  thetaR.over ((thetaP (F := F)).obj Z)

/-- The slice ring over a chart on the big flat site. -/
abbrev thetaRFl (Z : thetaCharts (F := F)) :
    Sheaf (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).over ((thetaQ (F := F)).obj Z)) CommRingCat.{1} :=
  thetaT.over ((thetaQ (F := F)).obj Z)

/-- The chosen ringed-topos morphism from the big flat site to the small etale site. -/
def thetaVmap (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) : Sheaf.RingedToposMorphism (thetaR (F := F)) (thetaT (F := F) (site := site)) :=
  (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose

/-- The chosen geometric comparison isomorphism of chart functors. -/
def thetaD (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    (thetaVmap (site := site) hStk hX).geometric.R ⋙ sheafToPresheaf (etaleTopology (sliceExtension F)) (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (thetaP (F := F)).op ≅
      sheafToPresheaf (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology)) (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj (thetaQ (F := F)).op :=
  (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose_spec.choose

/-- The chart comparison map at a chart. -/
def thetaChartMap (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :=
  geometricChartComparison (thetaP (F := F)) (thetaQ (F := F)) (thetaVmap (site := site) hStk hX).geometric (thetaD (site := site) hStk hX) Z

/-- The per-chart assertion from the chosen data: the chart comparison is an
isomorphism and chart-slice data exists. -/
theorem thetaChart (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    IsIso (thetaChartMap (site := site) hStk hX Z) ∧ Nonempty (ChartSliceData (thetaR (F := F))
      (thetaT (F := F) (site := site)) (thetaVmap (site := site) hStk hX) ((thetaP (F := F)).obj Z)
      ((thetaQ (F := F)).obj Z) (thetaChartMap (site := site) hStk hX Z)) :=
  (bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose_spec.choose_spec.choose_spec.2 Z

/-- Chart-slice data at a chart. -/
def thetaDat (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    ChartSliceData (thetaR (F := F)) (thetaT (F := F) (site := site))
      (thetaVmap (site := site) hStk hX) ((thetaP (F := F)).obj Z) ((thetaQ (F := F)).obj Z)
      (thetaChartMap (site := site) hStk hX Z) :=
  (thetaChart (site := site) hStk hX Z).2.some

/-- The slice ringed-topos morphism at a chart. -/
def thetaVZ (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    Sheaf.RingedToposMorphism (thetaREt Z) (thetaRFl (site := site) Z) :=
  (thetaDat (site := site) hStk hX Z).vA

end HodgeAtoms.Stack
