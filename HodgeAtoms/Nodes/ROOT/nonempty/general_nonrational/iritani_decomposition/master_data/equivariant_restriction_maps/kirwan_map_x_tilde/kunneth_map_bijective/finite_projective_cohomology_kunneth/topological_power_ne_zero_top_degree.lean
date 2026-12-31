module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_nonzero_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_complement_vanishes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_step
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

/-- The top Alexander--Whitney cup power of the complex coefficient image of the topological
first Chern class of the weight-one line bundle on `ℂℙⁿ` is nonzero. -/
@[blueprint "topological_power_ne_zero_top_degree"]
theorem topologicalChernClass_topPower_ne_zero (n : ℕ) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let HP : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
    let t : HP 2 := complexIntegralClass P 2
      ((cochainModelComparison ℤ P 2).inv
        (integralLineFirstChernClass
          (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
          (Module.finrank_self ℂ)))
    (singularCohomologyCupPower P t).1 n ≠ 0 := by
  let P : TopCat := TopCat.of (TauCeti.ComplexProjectiveSpace n)
  let HP : ℕ → Type := fun d ↦
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
  let t : HP 2 := complexIntegralClass P 2
    ((cochainModelComparison ℤ P 2).inv
      (integralLineFirstChernClass
        (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
        (Module.finrank_self ℂ)))
  change (singularCohomologyCupPower P t).1 n ≠ 0
  let power := singularCohomologyCupPower P t
  have hbase : power.1 0 ≠ 0 := topologicalChernClass_cupPower_zero_ne_zero n
  have hstep : ∀ j, j < n → power.1 j ≠ 0 → power.1 (j + 1) ≠ 0 := by
    intro j hj hjpower
    have hvanish := topological_power_complement_vanishes n j hj
    have hinj := topologicalChernClass_cup_injective_of_zeroSectionCompl_isZero
      n j hj hvanish
    rw [power.2.2.1 j]
    intro hzero
    apply hjpower
    apply hinj
    simpa using hzero
  have hpower : ∀ j ≤ n, power.1 j ≠ 0 := by
    intro j hj
    induction j with
    | zero => exact hbase
    | succ j ih =>
        exact hstep j (by omega) (ih (by omega))
  exact hpower n le_rfl

end HodgeAtoms
