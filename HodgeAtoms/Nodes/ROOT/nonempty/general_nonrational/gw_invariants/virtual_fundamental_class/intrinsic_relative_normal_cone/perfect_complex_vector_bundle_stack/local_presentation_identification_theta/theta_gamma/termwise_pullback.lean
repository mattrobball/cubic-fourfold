module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_charts_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.theta_p_et_flf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.two_term_pullback

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
  {hStk : F.IsStack (Scheme.fppfTopology.over S)}
  {site : @StackBigFlatSite S F (fun T => hF (op T))}
  {hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X}

/-- Termwise computation of derived pullback along a chart morphism on an
etale two-term presentation complex: the cochain pullback comparison at the
etale two-term complex of a presentation arrow is an isomorphism, since its
terms are direct images of finite locally free flat realizations. -/
@[blueprint "theta_gamma_termwise_pullback_isIso"]
theorem thetaGamma_termwisePullback_isIso
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (Z : thetaCharts (F := F))
    (P : Arrow (FiniteLocallyFreeSheaf (thetaV Z))) :
    letI := thetaLocEt Z
    letI := thetaLocFl (site := site) Z
    IsIso ((Sheaf.ringedToposPullbackCochainComparison (thetaREt Z)
      (thetaRFl (site := site) Z) (thetaVZ (site := site) hStk hX Z)).app
      (((thetaPEt (site := site) hStk hX Z).mapArrow ⋙
        cochainDoubleFunctor (thetaBEt Z) (-1)).obj P)) :=
  letI := thetaLocEt Z
  letI := thetaLocFl (site := site) Z
  HodgeAtoms.isIso_pullbackCochainComparison_mapArrow_of_finiteLocallyFree
    (thetaVZ (site := site) hStk hX Z) (-1) (thetaPEt (site := site) hStk hX Z)
    (thetaPEt_isFiniteLocallyFree hStk hX Z) P

end HodgeAtoms.Stack
