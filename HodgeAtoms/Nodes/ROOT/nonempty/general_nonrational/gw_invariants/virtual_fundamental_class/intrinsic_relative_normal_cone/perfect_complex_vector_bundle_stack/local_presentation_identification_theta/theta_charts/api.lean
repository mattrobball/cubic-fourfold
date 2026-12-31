module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit

public noncomputable section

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

/-- The chart comparison map is the geometric chart comparison. -/
theorem thetaChartMap_eq (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    thetaChartMap (site := site) hStk hX Z =
      geometricChartComparison (thetaP (F := F)) (thetaQ (F := F))
        (thetaVmap (site := site) hStk hX).geometric (thetaD (site := site) hStk hX) Z := by rfl

/-- The slice ringed-topos morphism at a chart is the `vA` field of the
chart-slice data. -/
theorem thetaVZ_eq_dat (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    thetaVZ (site := site) hStk hX Z = (thetaDat (site := site) hStk hX Z).vA := by rfl

/-- The slice ringed-topos morphism at a chart, unfolded to the chosen
chart-slice data from the big flat site data. -/
theorem thetaVZ_eq (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F)) :
    thetaVZ (site := site) hStk hX Z =
      (((bigFlatToSmallEtaleRingedTopos_exists F hF hStk site hX).choose_spec.choose_spec.choose_spec.2 Z).2.some).vA := by rfl

/-- The chart counit at a chart, in theta terms: pulling back the etale
realization of a flat realization term recovers the term. -/
theorem thetaVZ_counit_isIso (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (M : FiniteLocallyFreeSheaf (thetaV Z)) :
    IsIso ((Sheaf.modulePullbackDirectImageCounit (thetaREt Z) (thetaRFl (site := site) Z)
      (thetaVZ (site := site) hStk hX Z)).app
        (((FiniteLocallyFreeSheaf.toQuasicoherent (thetaV Z)) ⋙
          (flatSlice_vectorModuleRealizationBundle F site ((thetaQ (F := F)).obj Z)).functor).obj M)) := by
  rw [thetaVZ_eq]
  convert localPresentation_identification_counit F hF hStk site hX Z M using 1

end HodgeAtoms.Stack
