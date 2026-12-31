module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Sum the genus-zero primary correlators over the homology classes represented
by stable maps of a fixed effective numerical class. -/
@[blueprint "numerical_primary_correlator"]
noncomputable def numericalPrimaryCorrelator
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    _root_.MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin n =>
        ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) ℂ :=
  ∑ β ∈ (private_decl% (representedStableMapHomologyClasses_finite Y d)).toFinset, primaryCorrelator Y n β

end HodgeAtoms
