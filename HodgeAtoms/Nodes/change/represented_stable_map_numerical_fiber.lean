module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Homology classes in a numerical fibre, labelled by their degree so that
the common numerical projection is defined without extending it to all of H₂. -/
@[blueprint "represented_stable_map_numerical_fiber"]
def representedStableMapNumericalFiber (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    Finset (effectiveNumericalCurveClasses Y.structureMap × IntegralSingularHomology 2 (ComplexPoint Y.over)) :=
  (private_decl% (representedStableMapHomologyClasses_finite Y d)).toFinset.map
    ⟨fun b => (d, b), fun _ _ h => congrArg Prod.snd h⟩

theorem mem_representedStableMapNumericalFiber (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (c : effectiveNumericalCurveClasses Y.structureMap × IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    c ∈ representedStableMapNumericalFiber Y d ↔
      c.2 ∈ representedStableMapHomologyClasses Y.over c.1 ∧ c.1 = d := by
  obtain ⟨e, b⟩ := c
  constructor
  · intro hc
    obtain ⟨b', hb', eqn⟩ := Finset.mem_map.mp hc
    change (d, b') = (e, b) at eqn
    cases eqn
    exact ⟨(Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite Y d)).mp hb', rfl⟩
  · rintro ⟨hb, he⟩
    change e = d at he
    subst e
    exact Finset.mem_map.mpr ⟨b, (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite Y d)).mpr hb, rfl⟩

end HodgeAtoms
