module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.iff_log_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.moduli_dimension_step

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Universally injective maps cannot contract any component of a geometric fibre. -/
theorem isStableMap_of_universallyInjective {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (hf : UniversallyInjective F.map) : F.IsStableMap := by
  refine (HodgeAtoms.isStableMap_iff F).mpr ?_
  intro K _ _ s E hE
  have hi : UniversallyInjective (F.pullback s).map :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) (F.isPullback_pullback_map s).flip hf
  have hs : E.Subsingleton :=
    Set.subsingleton_of_image (F.pullback s).map.injective E hE.subsingleton_image
  have hmem := hE.mem_irreducibleComponents
  have : IrreducibleSpace E := isIrreducible_iff_irreducibleSpace.mp hmem.1
  have hz : topologicalKrullDim E = 0 :=
    TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr ((Set.subsingleton_coe E).mpr hs)
  have ho := TauCeti.isPureDimensional_iff.mp
    (prestableFamily_isPureDimensional_one (F.pullback s).curve.toBase) E hmem
  have ho' : topologicalKrullDim E = 1 := by simpa only [Nat.cast_one] using ho
  exact False.elim (one_ne_zero (ho'.symm.trans hz))

end HodgeAtoms.Stack
