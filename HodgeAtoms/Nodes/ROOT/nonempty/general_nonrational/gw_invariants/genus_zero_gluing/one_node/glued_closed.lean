module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_pushout
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
universe u

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

/-- The node sections and both pieces are closed. -/
theorem OneNodeGlued.closed {S Y : Scheme.{u}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
    {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {a₁ : Fam(sY,n₁)} {a₂ : Fam(sY,n₂)}
    {a : Fam(sY,k)} (g : OneNodeGlued i₁ i₂ e a₁ a₂ a) :
    (IsClosedImmersion (g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁) ∧
      IsClosedImmersion (g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂)) ∧
      IsClosedImmersion g.left ∧ IsClosedImmersion g.right := by
  have : IsIso g.baseLeft.inv.left := ((Over.forget S).mapIso g.baseLeft).isIso_inv
  have : IsIso g.baseRight.inv.left := ((Over.forget S).mapIso g.baseRight).isIso_inv
  let s := g.baseLeft.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁
  let t := g.baseRight.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂
  have hs : IsClosedImmersion s := inferInstance
  have ht : IsClosedImmersion t := inferInstance
  have := hasPushout_of_isClosedImmersion s t
  have h1 : IsClosedImmersion (pushout.inl s t) :=
    Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion _ _
  have h2 : IsClosedImmersion (pushout.inr s t) :=
    Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion _ _
  have h : IsPushout s t g.left g.right := g.isPushout
  refine ⟨⟨hs, ht⟩, ?_⟩
  have e1 : IsClosedImmersion (pushout.inl s t ≫ h.isoPushout.inv) := inferInstance
  have e2 : IsClosedImmersion (pushout.inr s t ≫ h.isoPushout.inv) := inferInstance
  rw [h.inl_isoPushout_inv] at e1
  rw [h.inr_isoPushout_inv] at e2
  exact ⟨e1, e2⟩

end HodgeAtoms
