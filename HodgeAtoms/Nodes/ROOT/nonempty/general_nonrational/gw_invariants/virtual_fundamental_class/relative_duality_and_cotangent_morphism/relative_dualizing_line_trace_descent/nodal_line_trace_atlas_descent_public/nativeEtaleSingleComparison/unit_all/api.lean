module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Sheaf
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms
universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The arrow from the étale realization of the structure sheaf of a scheme to the structure sheaf of
its small étale site is an isomorphism. -/
theorem nativeEtaleStructureSheaf_isIso_universe (T : Scheme.{u}) : IsIso (nativeEtaleStructureSheaf T) := by
  let B := (zariskiLiftedCommRingSheaf.{u,u+1} T).1
  let e : (nativeZariskiModuleLift T).obj (SheafOfModules.unit T.ringCatSheaf) ≅
      SheafOfModules.unit (ringCatSheaf B) := TauCeti.SheafOfModules.sheafificationUnitIso B
  have hunit : SheafOfModules.isFiniteLocallyFree (ringCatSheaf B) (SheafOfModules.unit (ringCatSheaf B)) :=
    (SheafOfModules.isFiniteLocallyFree (ringCatSheaf B)).prop_unit
  have h : IsIso (nativeEtaleSingleComparison T 0 (SheafOfModules.unit T.ringCatSheaf)) :=
    nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree _
      ((SheafOfModules.isFiniteLocallyFree (ringCatSheaf B)).prop_of_iso e.symm hunit)
  let := modulePullbackMonoidal (zariskiLiftedCommRingSheaf.{u, u+1} T).1
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor) (etaleZariskiRingedToposMorphism T)
  unfold nativeEtaleStructureSheaf
  infer_instance

end HodgeAtoms
