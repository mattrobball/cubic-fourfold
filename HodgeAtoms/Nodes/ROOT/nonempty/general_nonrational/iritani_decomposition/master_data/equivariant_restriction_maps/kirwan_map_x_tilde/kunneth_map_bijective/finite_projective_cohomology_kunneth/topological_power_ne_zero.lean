module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_ne_zero_top_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.singular_power_nonzero_of_top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- For `j ≤ n`, the `j`th Alexander--Whitney cup power of the complex coefficient image of the
topological first Chern class of the weight-one line bundle on `ℂℙⁿ` is nonzero. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_ne_zero"]
theorem topologicalChernClass_cupPower_ne_zero (n j : ℕ) (hj : j ≤ n) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let HP : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
    let t : HP 2 := complexIntegralClass P 2
      ((cochainModelComparison ℤ P 2).inv
        (integralLineFirstChernClass
          (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
          (Module.finrank_self ℂ)))
    (singularCohomologyCupPower P t).1 j ≠ 0 := by
  let P : TopCat := TopCat.of (TauCeti.ComplexProjectiveSpace n)
  let HP : ℕ → Type := fun d ↦
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
  let t : HP 2 := complexIntegralClass P 2
    ((cochainModelComparison ℤ P 2).inv
      (integralLineFirstChernClass
        (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
        (Module.finrank_self ℂ)))
  change (singularCohomologyCupPower P t).1 j ≠ 0
  exact singularPower_ne_zero_of_top t n j hj
    (topologicalChernClass_topPower_ne_zero n)

end HodgeAtoms
