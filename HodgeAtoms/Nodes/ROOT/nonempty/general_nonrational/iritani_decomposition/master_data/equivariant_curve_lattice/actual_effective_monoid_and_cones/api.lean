module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones

public section

/-- The effective monoid in the first component is the image under the coordinate map. -/
theorem actualEffectiveMonoidAndCones_fst
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (c : B →+ A × (Fin 3 → ℤ)) (M : AddSubmonoid B) :
    (actualEffectiveMonoidAndCones c M).1 = M.map c := by
  rfl
