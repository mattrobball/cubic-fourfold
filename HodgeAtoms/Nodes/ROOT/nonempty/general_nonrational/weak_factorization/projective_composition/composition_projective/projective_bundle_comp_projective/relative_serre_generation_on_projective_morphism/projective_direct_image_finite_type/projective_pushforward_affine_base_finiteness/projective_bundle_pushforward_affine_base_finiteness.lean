module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite.stacks_proper_coherence_bridge

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- For the relative projectivization `Proj_S (Sym E)`, formed for an arbitrary
finite-type quasi-coherent module `E` (not necessarily locally free), a finite-type
quasi-coherent module has finite sections over every affine open of a locally Noetherian base. -/
@[blueprint "projective_bundle_pushforward_affine_base_finiteness"]
theorem projective_bundle_pushforward_affine_base_finiteness
    (S : Scheme.{u}) [IsLocallyNoetherian S] (E : S.Modules)
    [E.IsQuasicoherent] [E.IsFiniteType]
    (N : E.projectiveBundle.Modules) [N.IsQuasicoherent] [N.IsFiniteType]
    (U : S.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ(S, U)
      Γ((Scheme.Modules.pushforward E.projectiveBundleπ).obj N, U) := by
  have _ : IsProper E.projectiveBundleπ := E.isProper_projectiveBundleπ
  obtain ⟨hqc, hft⟩ :=
    HodgeAtoms.StacksBridge.stacks_proper_pushforward_qc_ft E.projectiveBundleπ N
  exact ((Scheme.Modules.pushforward E.projectiveBundleπ).obj N).finite_sections_of_isAffineOpen U hU

end HodgeAtoms
