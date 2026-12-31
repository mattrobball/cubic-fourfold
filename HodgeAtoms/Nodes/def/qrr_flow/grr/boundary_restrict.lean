module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- An isomorphism that restricts in both directions induces a branch isomorphism. -/
theorem qrrBranchIso {L R X V : Scheme.{0}} (l : L ⟶ X) (r : R ⟶ V) [Mono l] [Mono r]
    (f : X ≅ V) (h : ∃ a : L ⟶ R, a ≫ r = l ≫ f.hom)
    (k : ∃ b : R ⟶ L, b ≫ l = r ≫ f.inv) :
    ∃ e : L ≅ R, e.hom ≫ r = l ≫ f.hom := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply (cancel_mono l).mp
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply (cancel_mono r).mp
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {a₁ a₁' : Fam(sY,n₁)} {a₂ a₂' : Fam(sY,n₂)} {a a' : Fam(sY,k)}

/-- Two pairs inducing the same arrow of glued families agree on both branches. -/
theorem qrrGluedFaithful (g : OneNodeGlued i₁ i₂ e a₁ a₂ a)
    (g' : OneNodeGlued i₁ i₂ e a₁' a₂' a') (f : a ⟶ a')
    (l l' : a₁ ⟶ a₁') (r r' : a₂ ⟶ a₂')
    (bl : l.base = l'.base) (br : r.base = r'.base)
    (hl : g.left ≫ markedMapCurveMap f = markedMapCurveMap l ≫ g'.left)
    (hl' : g.left ≫ markedMapCurveMap f = markedMapCurveMap l' ≫ g'.left)
    (hr : g.right ≫ markedMapCurveMap f = markedMapCurveMap r ≫ g'.right)
    (hr' : g.right ≫ markedMapCurveMap f = markedMapCurveMap r' ≫ g'.right) :
    l = l' ∧ r = r' := by
  obtain ⟨_, hL, hR⟩ := g'.closed
  exact ⟨markedMapCurveMap_ext bl ((cancel_mono g'.left).mp (hl.symm.trans hl')),
    markedMapCurveMap_ext br ((cancel_mono g'.right).mp (hr.symm.trans hr'))⟩

/-- Equality on both pieces detects equality of arrows above the same base map. -/
theorem qrrGluedFull (g : OneNodeGlued i₁ i₂ e a₁ a₂ a)
    (f f' : a ⟶ a') (hb : f.base = f'.base)
    (hl : g.left ≫ markedMapCurveMap f = g.left ≫ markedMapCurveMap f')
    (hr : g.right ≫ markedMapCurveMap f = g.right ≫ markedMapCurveMap f') :
    f = f' :=
  markedMapCurveMap_ext hb (g.isPushout.hom_ext hl hr)

end HodgeAtoms
