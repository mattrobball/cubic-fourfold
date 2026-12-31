module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
import all HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.pot_cancel

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ps" Z:max => StackInGroupoids.toSchPseudofunctor Z

set_option backward.isDefEq.respectTransparency false in
/-- On a square of pieces, a compatible base change of the old restricted
theory is a restriction of the new global theory whenever the new piece
maps étale to the new ambient stack. -/
theorem piecePullback_of_compatible
    {X X' P P' B : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hP : IsDeligneMumford P} {hP' : IsDeligneMumford P'} {hB : IsAlgebraicStack B}
    (p : Ps X ⟶ Ps B) (g : Ps X' ⟶ Ps X)
    (j : Ps P ⟶ Ps X) (j' : Ps P' ⟶ Ps X') (r : Ps P' ⟶ Ps P)
    (σ : r ≫ j ≅ j' ≫ g) (het : IsRepresentableWith (HoldsViaSome @Etale) j')
    (E : RelativePerfectObstructionTheory p hX hB)
    (E' : RelativePerfectObstructionTheory (g ≫ p) hX' hB)
    (F : RelativePerfectObstructionTheory (j ≫ p) hP hB)
    (F' : RelativePerfectObstructionTheory (j' ≫ g ≫ p) hP' hB)
    (hg : E.IsBaseChangeCompatible E' g (𝟙 (Ps B)) (ρ_ (g ≫ p)).symm)
    (hj : Nonempty (E.Pullback F j (𝟙 (Ps B)) (ρ_ (j ≫ p)).symm))
    (hr : F.IsBaseChangeCompatible F' r (𝟙 (Ps B)) (overlapCellRight σ p)) :
    Nonempty (E'.Pullback F' j' (𝟙 (Ps B)) (ρ_ (j' ≫ g ≫ p)).symm) := by
  obtain ⟨a⟩ := hj
  have h : E.IsBaseChangeCompatible F' (r ≫ j) (𝟙 (Ps B))
      (α_ r j p ≪≫ overlapCellRight σ p) :=
    RelativePerfectObstructionTheory.IsBaseChangeCompatible.trans _
      (pastedCell_coherence r j p _ _) ⟨a.comparison, a.commutes⟩ hr
  have ht := h.congr_left σ (overlapCell_change σ p)
  have hf : E'.IsBaseChangeCompatible F' j' (𝟙 (Ps B)) (overlapCellLeft j' g p) :=
    RelativePerfectObstructionTheory.IsBaseChangeCompatible.cancel _
      (pastedCell_coherence j' g p _ _) hg ht
  obtain ⟨c, hc⟩ := hf
  exact ⟨⟨relativeDmCotangent_etale_isIso hX' hP' hB (g ≫ p) j' het
    E'.presentation F'.presentation, c, hc⟩⟩

end HodgeAtoms.Stack
