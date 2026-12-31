module
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Fin.VecNotation
public meta import HodgeAtoms.Blueprint.Attr

universe u v

@[expose] public section

/-- The monoid and cones formed from supplied numerical groups, coordinate map,
and effective submonoid. This definition does not construct those geometric inputs. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones"]
def actualEffectiveMonoidAndCones
    {A : Type u} {NW : Type v}
    [AddCommGroup A] [AddCommGroup NW]
    (coordinateMap : NW →+ A × (Fin 3 → ℤ))
    (effectiveMonoidW : AddSubmonoid NW) :
    AddSubmonoid (A × (Fin 3 → ℤ)) ×
      AddSubmonoid (A × (Fin 3 → ℤ)) ×
      AddSubmonoid (A × (Fin 3 → ℤ)) :=
  let qW := effectiveMonoidW.map coordinateMap
  (qW,
    qW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])},
    qW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, 0, 1])})
