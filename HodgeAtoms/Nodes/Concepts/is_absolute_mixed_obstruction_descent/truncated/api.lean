module

public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
import all HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
import all HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.truncated_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api

/-!
# An absolute mixed descent is a descent of the truncated arrow
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "Pt(" k ")" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))
local notation "hPt(" k ")" => (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack

/-- A mixed family which descends an equivariant obstruction theory also descends its truncated
arrow. -/
theorem isTruncatedMixedObstructionDescent_of_absolute {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {v : ℤ} {r₁ r₀ : ℕ} :
    ∀ (act : DmStackGroupAction (G := Tor(k, r).X) X.toStackOver.X X.toStackOver.toBase)
      (actS : DmStackGroupAction (G := Tor(k, r).X) Pt(k).X Pt(k).toBase)
      (m : EquivariantDmStackMorphism X.toStackOver.X Pt(k).X X.toStackOver.toBase Pt(k).toBase X.toStackOver.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := X.toStackOver) (Y := Pt(k)) m X.isDM.1 hPt(k)
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) X.toStackOver X.isDM.1)
        (groupSchemeActionProduct_isDeligneMumford Tor(k, r) Pt(k)
          (schemeStack_isDeligneMumford (Spec (CommRingCat.of k)))).isAlgebraicStack
        (inferInstance : Flat Tor(k, r).X.hom))
      (A : EdidinGrahamCompatibleObstructionTheories
        (absoluteEdidinGrahamMixedSpaces (stackActionQuotientForget Tor(k, r) X.stack X.action))
        (X.comparisons v) 0 r₁ r₀),
      IsAbsoluteMixedObstructionDescent X E A →
      IsTruncatedMixedObstructionDescent X act E.underlying.presentation E.phi
        E.sourceDescent A := by
  intro act actS m E A h
  refine (truncatedMixedObstructionDescent_iff X act E.underlying.presentation E.phi E.sourceDescent
    A).mpr fun a => ?_
  obtain ⟨p, e, b, hb, cell, hP, sqAtlas, afterAction, actAtlasCell, C, cartA, cart, -, -, isoZ, isoX, j, -,
    mark, comm⟩ := h.2 a
  refine ⟨p, e, b, hb, cell, hP, a.markedActionOverlap _ X.toStackOver act p e afterAction, C, ?_, ?_, ?_,
    isoZ, isoX, j, mark, ?_⟩
  · obtain ⟨sq, hA, hf, hs, -⟩ := cartA.exists_square
    exact ⟨sq, hA, hf, hs⟩
  · obtain ⟨sq, hA, hf, hs, -⟩ := cart.exists_square
    exact ⟨sq, hA, hf, hs⟩
  · rfl
  · exact truncatedPullback_square_phi E p hP _ _ j.hom _ comm

end HodgeAtoms
