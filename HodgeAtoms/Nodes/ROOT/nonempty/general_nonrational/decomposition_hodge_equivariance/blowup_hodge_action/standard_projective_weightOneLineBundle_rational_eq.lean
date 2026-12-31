module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.weight_one_chern_eq

public section

open CategoryTheory

namespace HodgeAtoms

/-- The rationalized integral first Chern class of the weight-one line bundle on `ℂℙ^d`
equals the rationalized image under the `ULift` comparison of the degree-two Euler class of that
line bundle. -/
theorem standardProjective_weightOneLineBundle_rational_eq (d : ℕ) :
    (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace d)) 2).hom
        (integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace d) ℂ
          (weightOneLineBundle d).Fiber (Module.finrank_self ℂ)) =
      (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace d)) 2).hom
        (singularCohomologyULiftEquiv ℤ
          (TopCat.of (TauCeti.ComplexProjectiveSpace d)) 2
          (TauCeti.complexEulerClass (r := 0) ℂ (weightOneLineBundle d).Fiber
            (Module.finrank_self ℂ))) := by
  rw [weightOneLineBundle_rationalHyperplane_eq d]
  congr 1
  rw [← TauCeti.lineFirstChernClass_def]
  exact (singularCohomologyULiftEquiv_apply ℤ
    (TopCat.of (TauCeti.ComplexProjectiveSpace d)) 2 _).symm

end HodgeAtoms
