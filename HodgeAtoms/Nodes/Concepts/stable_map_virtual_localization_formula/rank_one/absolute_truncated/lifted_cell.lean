module

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell_whisker

/-!
# Lifting a square through an equivalence of the base
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `l : B' ⟶ B` be an equivalence of stacks and let a square with corner `B` be given whose upper
side factors through `B'`. Then its right side `b : V ⟶ B` lifts to `B'`, and the square lifts to a
square with corner `B'`. -/
theorem exists_liftedCell {P' Y' B B' : StackInGroupoids.{u}} {V : Scheme.{u}}
    (l : StackInGroupoids.Hom B' B) (hl : l.IsFiberwiseEquiv)
    (b : StackInGroupoids.Hom (schemeStack V) B) (f' : StackInGroupoids.Hom Y' B')
    (q' : StackInGroupoids.Hom P' Y') (u' : StackInGroupoids.Hom P' (schemeStack V))
    (δ : Cell(P', B; (q'.vcomp f').vcomp l, u'.vcomp b)) :
    ∃ (b' : StackInGroupoids.Hom (schemeStack V) B') (β : Cell(schemeStack V, B; b'.vcomp l, b))
      (c' : (q' ≫ f' : P'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ u' ≫ b'),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c' l ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) u' b' l ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u' β = δ := by
  obtain ⟨b', ⟨β⟩⟩ := HodgeAtoms.Stack.exists_lift_of_isFiberwiseEquiv l hl V b
  have hl' : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (l.app a).toFunctor.IsEquivalence := by
    intro a
    have h := (StackInGroupoids.Hom.isFiberwiseEquiv_iff l).mp hl a.as.unop
    have ha : a = ⟨Opposite.op a.as.unop⟩ := rfl
    rw [ha]
    exact h
  obtain ⟨c', hc'⟩ := HodgeAtoms.Stack.exists_whiskerRightIso_eq_of_fullyFaithful
    (fun a => (hl' a).full) (fun a => (hl' a).faithful)
    (δ ≪≫ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u' β).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) u' b' l).symm)
  refine ⟨b', β, c', ?_⟩
  rw [hc']
  simp only [Iso.trans_assoc, Iso.symm_self_id_assoc, Iso.symm_self_id, Iso.trans_refl]

end HodgeAtoms
