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





/-- The slice derived dual at a chart, unfolded: it is the internal hom into
the slice structure sheaf (under the chosen derived closed structure on the
flat slice derived category) applied to the total left derived pullback along
the chart morphism. -/
theorem thetaDslice_obj (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (Y : @DerivedCategory (thetaBEt Z) _ _ (thetaLocEt Z)) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    letI := derived_monoidal_structure (thetaRFl (site := site) Z)
    letI := (derivedSheafMonoidalClosed (thetaRFl (site := site) Z)).some
    (thetaDslice (site := site) hStk hX Z).obj (op Y) =
      ((MonoidalClosed.internalHom.flip).obj
        (𝟙_ (@DerivedCategory (thetaBFl (site := site) Z) _ _ (thetaLocFl (site := site) Z)))).obj
        (op ((Sheaf.ringedToposTotalLeftPullback (thetaREt Z) (thetaRFl (site := site) Z)
          (thetaVZ (site := site) hStk hX Z)).obj Y)) := by
  simp only [thetaDslice_eq, chartDslice, thetaBFl]

/-- The flat realization at a chart, unfolded: quasicoherent realization of a
finite locally free sheaf followed by the flat slice realization functor. -/
theorem thetaPFl_obj (Z : thetaCharts (F := F)) (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    (thetaPFl (site := site) Z).obj M =
      (flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)).functor.obj
        ((FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z)).obj M) := by
  simp [thetaPFl]

/-- The etale realization at a chart, unfolded on objects. -/
theorem thetaPEt_obj (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    (thetaPEt (site := site) hStk hX Z).obj M =
      (Sheaf.moduleDirectImage (thetaVZ (site := site) hStk hX Z)).obj ((thetaPFl (site := site) Z).obj M) := by
  simp [thetaPEt_eq]

/-- The flat realization at a chart, unfolded on morphisms. -/
theorem thetaPFl_map (Z : thetaCharts (F := F)) {M M' : FiniteLocallyFreeSheaf (thetaV Z)}
    (f : M ⟶ M') :
    (thetaPFl (site := site) Z).map f =
      (flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)).functor.map
        ((FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z)).map f) := by
  simp [thetaPFl]

end HodgeAtoms.Stack
