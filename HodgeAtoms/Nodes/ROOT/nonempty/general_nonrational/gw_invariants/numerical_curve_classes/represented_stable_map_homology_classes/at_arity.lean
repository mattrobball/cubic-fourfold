module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.def.stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import Mathlib.Algebra.Category.Grp.Zero
public import TauCeti.RingTheory.LocalRing.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Integral homology classes represented by genus-zero stable maps of numerical class `d`
with exactly `n` markings. -/
@[blueprint "gw_represented_homology_classes_at_arity"]
noncomputable def representedStableMapHomologyClassesAtArity
    (Y : Over (Spec (.of ℂ))) [IsProper Y.hom] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.hom) :
    Set (Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :=
  let point := Over.mk (𝟙 (Spec (.of ℂ)))
  letI : LocallyOfFiniteType point.hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  {β | ∃ f : Stack.GenusZeroStableMap Y n β point,
    QuotientAddGroup.mk (markedMapPointImageCycle Y.hom f.toStableMap.obj) = d.1}

end HodgeAtoms
