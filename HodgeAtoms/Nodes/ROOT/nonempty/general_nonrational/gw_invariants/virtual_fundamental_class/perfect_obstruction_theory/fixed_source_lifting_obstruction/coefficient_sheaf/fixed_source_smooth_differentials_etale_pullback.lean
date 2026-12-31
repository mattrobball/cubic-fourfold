module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import TauCeti.CategoryTheory.EquivalenceRelation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Relative differentials commute with pullback along an étale map of bases. -/
@[blueprint "fixed_source_smooth_differentials_etale_pullback"]
theorem schemeDifferentialPair_pullback_etale_base {Y S T : Scheme.{u}}
    (q : Y ⟶ S) (j : T ⟶ S) [Etale j] :
    Nonempty
      ((Scheme.Modules.pullback (pullback.fst q j)).obj (HodgeAtoms.schemeDifferentialPair q).1 ≅
        (HodgeAtoms.schemeDifferentialPair (pullback.snd q j)).1) := by
  obtain ⟨e, -⟩ := schemeDifferentialPair_etaleComparison q
    (pullback.snd q j) (pullback.fst q j) j
    (pullback.condition)
  exact ⟨e⟩

end HodgeAtoms.Stack
