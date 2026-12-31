module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.proper_projection
import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow
open Topology TopologicalSpace
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

/-- Projection formula for the first Chern cap along a proper morphism. -/
theorem properPushforward_chernCap
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p]
    (M : Y.Modules) [SheafOfModules.isInvertible Y M] (n : ℤ)
    (b : ChowGroup X (n + 1)) :
    HodgeAtoms.Chow.ChowGroup.chernCap k M (n := n)
        (HodgeAtoms.Chow.ChowGroup.map k p b) =
      HodgeAtoms.Chow.ChowGroup.map k p
        (HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback p).obj M)
          (n := n) b) := by
  obtain ⟨α, rfl⟩ := cycleClass_surjective b
  rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  exact (HodgeAtoms.Chow.FirstChernCapCommute.properChowPushforward_cyclesChernCap_pullback
    k p M α).symm

/-- Projection formula for the iterated first Chern cap along a proper morphism. -/
theorem properPushforward_chernCapPow
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p]
    (M : Y.Modules) [SheafOfModules.isInvertible Y M]
    (d : ℕ) (n : ℤ) (b : ChowGroup X (n + (d : ℤ))) :
    HodgeAtoms.ChernOperators.chernCapPow k M d n
        (HodgeAtoms.Chow.ChowGroup.map k p b) =
      HodgeAtoms.Chow.ChowGroup.map k p
        (HodgeAtoms.ChernOperators.chernCapPow k
          ((Scheme.Modules.pullback p).obj M) d n b) := by
  haveI : SheafOfModules.isInvertible X ((Scheme.Modules.pullback p).obj M) := inferInstance
  have hmap_cast : ∀ {a b : ℤ} (h : a = b) (x : ChowGroup X a),
      Eq.mp (congrArg (ChowGroup Y) h) (HodgeAtoms.Chow.ChowGroup.map k p x) =
        HodgeAtoms.Chow.ChowGroup.map k p
          (Eq.mp (congrArg (ChowGroup X) h) x) := by
    intro a b h x
    cases h
    rfl
  induction d generalizing n with
  | zero =>
    rw [HodgeAtoms.ChernOperators.chernCapPow_zero_apply,
      HodgeAtoms.ChernOperators.chernCapPow_zero_apply]
    exact hmap_cast (add_zero n) _
  | succ d ih =>
    rw [HodgeAtoms.ChernOperators.chernCapPow_succ_apply
      (F := k) (X := Y) (L := M) (d := d) (k := n)
      (β := HodgeAtoms.Chow.ChowGroup.map k p b)]
    have hcast := hmap_cast
      (show n + (((d + 1 : ℕ) : ℤ)) = n + (d : ℤ) + 1 by push_cast; ring) b
    rw [hcast]
    let b' : ChowGroup X (n + (d : ℤ) + 1) :=
      Eq.mp (congrArg (ChowGroup X)
        (show n + (((d + 1 : ℕ) : ℤ)) = n + (d : ℤ) + 1 by push_cast; ring)) b
    rw [properPushforward_chernCap p M (n + (d : ℤ)) b']
    let b₂ : ChowGroup X (n + (d : ℤ)) :=
      HodgeAtoms.Chow.ChowGroup.chernCap k ((Scheme.Modules.pullback p).obj M)
        (n := n + (d : ℤ)) b'
    rw [ih n b₂]
    rw [HodgeAtoms.ChernOperators.chernCapPow_succ_apply
      (F := k) (X := X) (L := ((Scheme.Modules.pullback p).obj M))
      (d := d) (k := n) (β := b)]

end HodgeAtoms.Stack
