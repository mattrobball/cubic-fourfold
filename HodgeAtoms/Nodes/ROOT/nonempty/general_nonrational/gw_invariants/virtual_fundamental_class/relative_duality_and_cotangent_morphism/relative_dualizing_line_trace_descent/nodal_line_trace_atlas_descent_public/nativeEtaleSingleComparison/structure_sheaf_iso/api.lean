module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Sheaf
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The arrow from the étale realization of the structure sheaf of a scheme to the structure sheaf of
its small étale site is an isomorphism. -/
theorem nativeEtaleStructureSheaf_isIso (T : Scheme.{0}) : IsIso (nativeEtaleStructureSheaf T) := by
  have hunit : Scheme.Modules.isFiniteLocallyFree T (SheafOfModules.unit T.ringCatSheaf) :=
    (Scheme.Modules.isFiniteLocallyFree T).prop_unit
  have h : IsIso (nativeEtaleSingleComparison T 0 (SheafOfModules.unit T.ringCatSheaf)) :=
    nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree _
      (nativeZariskiModuleLift_isFiniteLocallyFree _ hunit)
  let := modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{0, 1} T).1
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) (etaleZariskiRingedToposMorphism T)
  unfold nativeEtaleStructureSheaf
  infer_instance

end HodgeAtoms
