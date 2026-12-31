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


/-- Modules over the slice ring on the small etale site. -/
abbrev thetaBEt (Z : thetaCharts (F := F)) :=
  SheafOfModules.{1} (ringCatSheaf (thetaREt Z))

/-- Modules over the slice ring on the big flat site. -/
abbrev thetaBFl (Z : thetaCharts (F := F)) :=
  SheafOfModules.{1} (ringCatSheaf (thetaRFl (site := site) Z))

/-- The localized derived category instance on global small etale modules. -/
def thetaLocA : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (thetaR (F := F)))) := by
  letI := derivedSheafLocallySmall (ringCatSheaf (thetaR (F := F)))
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf (thetaR (F := F))))
      (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))

/-- The localized derived category instance on global big flat modules. -/
def thetaLocB : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (thetaT (F := F) (site := site)))) := by
  letI := derivedSheafLocallySmall (ringCatSheaf (thetaT (F := F) (site := site)))
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf (thetaT (F := F) (site := site))))
      (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))

/-- The localized derived category instance on slice small etale modules. -/
def thetaLocEt (Z : thetaCharts (F := F)) : HasDerivedCategory.{1} (thetaBEt Z) := by
  letI := derivedSheafLocallySmall (ringCatSheaf (thetaREt Z))
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (thetaBEt Z) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))

/-- The localized derived category instance on slice big flat modules. -/
def thetaLocFl (Z : thetaCharts (F := F)) : HasDerivedCategory.{1} (thetaBFl (site := site) Z) := by
  letI := derivedSheafLocallySmall (ringCatSheaf (thetaRFl (site := site) Z))
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (thetaBFl (site := site) Z) (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))

/-- The flat realization at a chart. -/
abbrev thetaPFl (Z : thetaCharts (F := F)) :
    FiniteLocallyFreeSheaf (thetaV Z) ⥤ thetaBFl (site := site) Z :=
  FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z) ⋙
    (flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)).functor

/-- The etale realization at a chart. -/
def thetaPEt (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    FiniteLocallyFreeSheaf (thetaV Z) ⥤ thetaBEt Z :=
  thetaPFl (site := site) Z ⋙ Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z)

/-- The etale realization at a chart is the flat realization followed by
module direct image. -/
theorem thetaPEt_eq (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    thetaPEt (site := site) hStk hX Z =
      thetaPFl (site := site) Z ⋙ Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z) := by
  rfl

/-- The slice derived dual functor at a chart, in the localized derived categories. -/
def thetaDslice (hStk : F.IsStack (Scheme.fppfTopology.over S)) (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    (@DerivedCategory (thetaBEt Z) _ _ (thetaLocEt Z))ᵒᵖ ⥤
      @DerivedCategory (thetaBFl (site := site) Z) _ _ (thetaLocFl (site := site) Z) := by
  letI := thetaLocEt Z
  letI := thetaLocFl (site := site) Z
  exact chartDslice (thetaREt Z) (thetaRFl Z) (thetaVZ (site := site) hStk hX Z)

/-- The slice derived dual at a chart is the chart slice dual functor. -/
theorem thetaDslice_eq (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    thetaDslice (site := site) hStk hX Z =
      chartDslice (thetaREt Z) (thetaRFl Z) (thetaVZ (site := site) hStk hX Z) := by
  rfl

end HodgeAtoms.Stack
