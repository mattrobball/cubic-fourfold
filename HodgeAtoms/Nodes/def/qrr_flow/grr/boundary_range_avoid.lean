module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- A point of one glued piece outside the glued marking cannot lie in the image of
the other piece, and symmetrically with the pieces swapped. -/
@[blueprint "HodgeAtoms.qrrAvoidanceOfRange"]
theorem qrrAvoidanceOfRange {S Y : Scheme.{0}} {sY : Y ⟶ S} {n m k : ℕ}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {P : Fam(sY,n)} {Q : Fam(sY,m)} {D : Fam(sY,k)}
    (g : OneNodeGlued a b e P Q D) :
    (∀ p, p ∉ Set.range (P.fiber.of.obj.curve.marking a) → g.left p ∉ Set.range g.right) ∧
    (∀ p, p ∉ Set.range (Q.fiber.of.obj.curve.marking b) → g.right p ∉ Set.range g.left) := by
  obtain ⟨⟨hi, hj⟩, -, -⟩ := g.closed
  haveI : IsClosedImmersion (g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking a) := hi
  haveI : IsClosedImmersion (g.baseRight.inv.left ≫ Q.fiber.of.obj.curve.marking b) := hj
  obtain ⟨-, -, hpb, -⟩ := Stack.pushoutBasic_A4 (S := S) g.isPushout
  constructor
  · intro p hp hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨z, hz1, hz2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := g.right)
        p q hq.symm
    have hweq : P.fiber.of.obj.curve.marking a
        (g.baseLeft.inv.left (hpb.isoPullback.inv z)) = p := by
      rw [← Scheme.Hom.comp_apply g.baseLeft.inv.left (P.fiber.of.obj.curve.marking a)
          (hpb.isoPullback.inv z),
        ← Scheme.Hom.comp_apply hpb.isoPullback.inv
          (g.baseLeft.inv.left ≫ P.fiber.of.obj.curve.marking a) z,
        hpb.isoPullback_inv_fst, hz1]
    exact hp ⟨g.baseLeft.inv.left (hpb.isoPullback.inv z), hweq⟩
  · intro p hp hmem
    obtain ⟨q, hq⟩ := hmem
    obtain ⟨z, hz1, hz2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := g.left) (g := g.right)
        q p hq
    have hweq : Q.fiber.of.obj.curve.marking b
        (g.baseRight.inv.left (hpb.isoPullback.inv z)) = p := by
      rw [← Scheme.Hom.comp_apply g.baseRight.inv.left (Q.fiber.of.obj.curve.marking b)
          (hpb.isoPullback.inv z),
        ← Scheme.Hom.comp_apply hpb.isoPullback.inv
          (g.baseRight.inv.left ≫ Q.fiber.of.obj.curve.marking b) z,
        hpb.isoPullback_inv_snd, hz2]
    exact hp ⟨g.baseRight.inv.left (hpb.isoPullback.inv z), hweq⟩

end HodgeAtoms
