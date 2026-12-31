module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api

public section

open CategoryTheory

namespace HodgeAtoms

/-- The rationalized integral first Chern class of the weight-one line bundle on `ℂℙ^n`
equals the rationalized image of `TauCeti.lineFirstChernClass` under the `ULift` cochain
comparison in degree `2`. -/
theorem weightOneLineBundle_rationalHyperplane_eq (n : ℕ) :
    (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2).hom
        (integralLineFirstChernClass (TauCeti.ComplexProjectiveSpace n) ℂ
          (HodgeAtoms.weightOneLineBundle n).Fiber (Module.finrank_self ℂ)) =
      (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2).hom
        ((HomologicalComplex.homologyMap
            (singularCochainULiftIso ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace n))).1.hom 2).hom
          (TauCeti.lineFirstChernClass ℂ
            (HodgeAtoms.weightOneLineBundle n).Fiber (Module.finrank_self ℂ))) :=
  congrArg (integralCoefficientMap (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2).hom
    ((integralLineFirstChernClass_eq (TauCeti.ComplexProjectiveSpace n) ℂ
        (HodgeAtoms.weightOneLineBundle n).Fiber (Module.finrank_self ℂ)).trans
      (singularCohomologyULiftEquiv_apply ℤ
        (TopCat.of (TauCeti.ComplexProjectiveSpace n)) 2 _))

end HodgeAtoms
