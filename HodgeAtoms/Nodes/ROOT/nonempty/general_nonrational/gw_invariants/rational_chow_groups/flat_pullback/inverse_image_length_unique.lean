module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The generic Artinian length along a reduced inverse-image component is independent
of the choice of étale atlas and generic lift. -/
@[blueprint "dm_stack_inverse_image_length_unique"]
theorem inverse_image_length_unique
    {B : Scheme.{u}} {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X) {a b : ℚ}
    (ha : HasFlatPullbackLength f V Z a) (hb : HasFlatPullbackLength f V Z b) :
    a = b := by
  obtain ⟨_hcomp, A, hA, p, hpe, hps, x, hxgen, hT, rfl⟩ :=
    (HasFlatPullbackLength_iff f V Z a).mp ha
  obtain ⟨_hcomp', C', hC', q, hqe, hqs, y, hygen, hT', rfl⟩ :=
    (HasFlatPullbackLength_iff f V Z b).mp hb
  have hcoefA : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) x =
      ((Module.length (A.presheaf.stalk x) (A.presheaf.stalk x)).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hxgen]
  have hcoefB : (@SchemeFundamentalCyclePreparation.genericComponentLengthCycle C' hC') y =
      ((Module.length (C'.presheaf.stalk y) (C'.presheaf.stalk y)).toNat : ℤ) := by
    simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hygen]
  obtain ⟨C, _hC, u, v, c, _hcgen, hue, hve, huca, hvcb⟩ :=
    inverseImageAtlasCommonRefinement f V Z A hA p hpe hps x hxgen hT C' hC' q hqe hqs y hygen hT'
  have hlenA := etaleStalkLengthInvariant u hue c x huca
  have hlenB := etaleStalkLengthInvariant v hve c y hvcb
  rw [hcoefA, hcoefB, hlenA.symm.trans hlenB]

end HodgeAtoms.Stack
