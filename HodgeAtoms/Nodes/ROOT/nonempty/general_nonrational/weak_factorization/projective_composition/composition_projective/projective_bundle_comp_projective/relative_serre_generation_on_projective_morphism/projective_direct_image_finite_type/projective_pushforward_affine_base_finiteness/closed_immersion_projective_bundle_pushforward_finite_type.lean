module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite.stacks_proper_coherence_bridge

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- A closed immersion into a projective bundle over a Noetherian scheme pushes a
finite-type quasi-coherent module forward to a finite-type quasi-coherent module. -/
@[blueprint "closed_immersion_projective_bundle_pushforward_finite_type"]
theorem closed_immersion_projective_bundle_pushforward_finite_type
    (S : Scheme.{u}) [IsNoetherian S] (E : S.Modules)
    [E.IsQuasicoherent] [E.IsFiniteType] (X : Scheme.{u})
    (i : X ⟶ E.projectiveBundle) [IsClosedImmersion i]
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent ∧
      ((Scheme.Modules.pushforward i).obj M).IsFiniteType := by
  have _ : IsProper E.projectiveBundleπ := E.isProper_projectiveBundleπ
  have _ : IsLocallyNoetherian E.projectiveBundle :=
    LocallyOfFiniteType.isLocallyNoetherian E.projectiveBundleπ
  exact HodgeAtoms.StacksBridge.stacks_closed_immersion_pushforward_qc_ft i M

end HodgeAtoms
