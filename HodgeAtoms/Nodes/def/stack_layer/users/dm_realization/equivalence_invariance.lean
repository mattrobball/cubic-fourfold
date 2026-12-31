module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.dm_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.qcqs_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Invariance of the finite-type, Deligne–Mumford and properness notions under equivalence
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For stacks `𝒳`, `𝒴` over a scheme `B` and a morphism `e : 𝒳 ⟶ 𝒴` over `B` whose component
over every scheme is an equivalence of fibre groupoids: finite type, the unramified-diagonal form
of the Deligne–Mumford condition (an algebraic stack whose `Isom_T(a, b) ⟶ h_T` is formally
unramified and locally of finite type on some étale presentation), separatedness, universal
closedness, properness and the quasi-compact quasi-separated diagonal each hold for `𝒳` if and
only if they hold for `𝒴`. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance"]
theorem equivalence_invariance {B : Scheme.{u}} {𝒳 𝒴 : StackOver B} (e : StackOver.Hom 𝒳 𝒴)
    (he : e.left.IsFiberwiseEquiv) :
    (dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 ↔
      dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒴) ∧
    ((IsAlgebraicStack 𝒳.X ∧
      ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X) (R : SpaceRep a b),
        ∃ π : EtalePresentation R.isomSpace,
          FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
            LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) ↔
      (IsAlgebraicStack 𝒴.X ∧
        ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒴.X) (R : SpaceRep a b),
          ∃ π : EtalePresentation R.isomSpace,
            FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
              LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)))) ∧
    (dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ↔
      dmFiniteTypeProperStacks.IsSeparatedStack 𝒴) ∧
    (dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 ↔
      dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒴) ∧
    (dmFiniteTypeProperStacks.IsProperStack 𝒳 ↔ dmFiniteTypeProperStacks.IsProperStack 𝒴) ∧
    (dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒳.X ↔
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal 𝒴.X) := by
  obtain ⟨e', he'⟩ := equivalence_invariance_inverse e he
  have hft : dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 ↔
      dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒴 :=
    ⟨equivalence_invariance_finite_type e he, equivalence_invariance_finite_type e' he'⟩
  have hsep : dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ↔
      dmFiniteTypeProperStacks.IsSeparatedStack 𝒴 :=
    ⟨equivalence_invariance_separated e he, equivalence_invariance_separated e' he'⟩
  have huc : dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳 ↔
      dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒴 :=
    ⟨equivalence_invariance_universally_closed e he,
      equivalence_invariance_universally_closed e' he'⟩
  refine ⟨hft,
    ⟨equivalence_invariance_dm_diagonal e.left he, equivalence_invariance_dm_diagonal e'.left he'⟩,
    hsep, huc, ?_,
    ⟨equivalence_invariance_qcqs_diagonal e.left he,
      equivalence_invariance_qcqs_diagonal e'.left he'⟩⟩
  -- Proper is finite type, separated and universally closed.
  change (dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒳 ∧
      dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 ∧
      dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒳) ↔
    (dmFiniteTypeProperStacks.IsFiniteTypeStack 𝒴 ∧
      dmFiniteTypeProperStacks.IsSeparatedStack 𝒴 ∧
      dmFiniteTypeProperStacks.IsUniversallyClosedStack 𝒴)
  exact and_congr hft (and_congr hsep huc)

end HodgeAtoms.Stack
