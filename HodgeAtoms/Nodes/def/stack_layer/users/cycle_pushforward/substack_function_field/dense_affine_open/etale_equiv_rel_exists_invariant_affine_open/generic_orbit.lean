module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.Sober
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `s, t : R ⟶ U` be étale morphisms to an irreducible scheme `U` with generic point `ξ`.
If `s r = ξ` then `t r = ξ`: the étale map `t` is flat, so generalizations lift along it, and the
fibre of the étale map `s` over `ξ` is discrete (Stacks Project Tags 03HV, 02GL). -/
@[blueprint "etale_pair_generic_point_fibre"]
theorem etale_pair_apply_eq_genericPoint {R U : Scheme.{u}} [IrreducibleSpace U]
    (s t : R ⟶ U) [Etale s] [Etale t] (r : R) (hr : s r = genericPoint U) :
    t r = genericPoint U := by
  obtain ⟨r', hr'r, hr'⟩ := Flat.generalizingMap t (genericPoint_specializes (t r))
  have hsr' : s r' = genericPoint U := by
    have h : s r' ⤳ s r := hr'r.map s.continuous
    rw [hr] at h
    exact (h.antisymm (genericPoint_specializes _)).eq
  have hrr : r' = r :=
    (s.isDiscrete_preimage_singleton (genericPoint U)).eq_of_specializes hr'r hsr' hr
  rw [← hrr, hr']

end HodgeAtoms.Stack
