module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A generic flat-pullback length along an inverse-image component is nonzero: it is
the coefficient of the generic-component length cycle at a generic point of a locally
Noetherian étale atlas, and the stalk at a generic point is a nonzero Artinian local
ring of finite length at least one. -/
@[blueprint "has_flat_pullback_length_ne_zero"]
theorem hasFlatPullbackLength_ne_zero {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X) {m : ℚ}
    (h : HasFlatPullbackLength f V Z m) : m ≠ 0 := by
  obtain ⟨_, A, hA, _, _, _, a, ha, _, hm⟩ :=
    (HasFlatPullbackLength_iff f V Z m).mp h
  haveI : IsLocallyNoetherian A := hA
  have hcoef : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a =
      ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, ha]
  have hne_top := SchemeFundamentalCyclePreparation.genericStalk_length_ne_top A ⟨a, ha⟩
  have hpos : (0 : ℕ∞) <
      Module.length (A.presheaf.stalk a) (A.presheaf.stalk a) := Module.length_pos
  have htoNat : 0 <
      (Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat :=
    ENat.toNat_pos hpos.ne' hne_top
  rw [hm, hcoef]
  simpa using htoNat.ne'

end HodgeAtoms.Stack

