module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.isQuasiCompactStackHom_iff
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.scheme_to_stack_fibre_projection_quasi_compact
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme morphism into an algebraic stack with quasi-compact relative Isom projections is
quasi-compact when its induced structure map is quasi-compact. -/
@[blueprint "separated_scheme_to_stack_quasi_compact"]
theorem separated_scheme_to_stack_quasi_compact {B U : Scheme.{u}} {Y : StackOver B}
    (hY : IsAlgebraicStack Y.X ∧
      ∀ (T : Scheme.{u}) (x y : StackInGroupoids.Hom (schemeStack T) Y.X),
        Y.str ((x.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        Y.str ((y.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
        ∀ R : SpaceRep x y, IsQuasiCompactHom R.isomToBase)
    (a : StackInGroupoids.Hom (schemeStack U) Y.X)
    (ha : QuasiCompact (Y.str ((a.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))) :
    dmFiniteTypeProperStacks.IsQuasiCompactStackHom a := by
  rw [isQuasiCompactStackHom_iff, isRepresentableWith_iff]
  have hrep : IsRepresentableWith (fun _ _ _ => True) a := hY.1.diagonal U a
  rcases (isRepresentableWith_iff (P := fun _ _ _ => True) a).mp hrep with
    ⟨hU, hYgroup, htests⟩
  refine ⟨hU, hYgroup, ?_⟩
  intro T t
  obtain ⟨R, _⟩ := htests T t
  exact ⟨R, scheme_to_stack_fibre_projection_quasi_compact hY.2 a t ha R⟩

end HodgeAtoms.Stack
