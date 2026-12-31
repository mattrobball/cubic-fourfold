module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import all TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
import Hironaka.AnalyticSpace.KSpace
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Genus zero families: the fibrewise arithmetic genus

New-layer restatement (any base scheme, no base field) of the old node
`…stable_map_groupoid.arithmetic_genus_zero.family_fiber_agreement` (stated there for a base over
`Spec ℂ` and geometric points over `ℂ`). The arithmetic genus `p_a = 1 - χ(𝒪)` is the project's
`arithmeticGenus`, a general definition about proper schemes over a field that is stated at
universe `0`; this lemma is stated at that universe.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

noncomputable section

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid in
/-- A prestable family `π : X ⟶ S` (Tau Ceti's `PrestableFamily`) has genus zero exactly when
every geometric fibre `X ×_S Spec K` (`K` algebraically closed, `s : Spec K ⟶ S`), a proper
`K`-scheme of dimension at most one, has arithmetic genus `p_a = 1 - χ(𝒪) = 0`. -/
@[blueprint "def.stack_layer.users.stable_maps.arithmetic_genus_zero"]
theorem genusZero_iff_fiber_arithmeticGenus_zero {X S : Scheme.{0}} (π : X ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π] :
    GenusZero π ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
        let D := pullback π s
        letI : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
        letI : IsProper (D ↘ Spec (.of K)) :=
          show IsProper (pullback.snd π s) from inferInstance
        arithmeticGenus K D
          ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
            (pullback.snd π s)).mp inferInstance).2 = 0 := by
  have hfiber (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
      let D := pullback π s
      letI : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      letI : IsProper (D ↘ Spec (.of K)) :=
        show IsProper (pullback.snd π s) from inferInstance
      arithmeticGenus K D
        ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field
          (pullback.snd π s)).mp inferInstance).2 = 0 ↔
        Subsingleton (Cohomology (X := D) (SheafOfModules.unit D.ringCatSheaf) 1) := by
    dsimp only
    let D : Scheme.{0} := pullback π s
    let : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    have : IsProper (D ↘ Spec (.of K)) :=
      show IsProper (pullback.snd π s) from inferInstance
    have : ConnectedSpace D :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd π s)
    have hnodal := prestableFamily_geometricFiber_nodal π K s
    have : AlgebraicGeometry.IsReduced D := hnodal.1
    have hpure : TauCeti.IsPureDimensional 1 D := hnodal.2.1
    exact (arithmetic_genus_formula K D hpure).2.2
  constructor
  · intro h K _ _ s
    exact (hfiber K s).mpr (h K s)
  · intro h K _ _ s
    exact (hfiber K s).mp (h K s)

end

end HodgeAtoms.Stack
