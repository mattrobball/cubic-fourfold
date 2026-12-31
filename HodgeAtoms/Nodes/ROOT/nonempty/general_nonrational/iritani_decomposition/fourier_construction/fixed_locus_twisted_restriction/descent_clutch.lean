module
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The cell of the pasted square is the given cell, up to unitors. -/
private theorem bigJFixed_descent_clutch_cell {𝓑 : Type*} [Bicategory 𝓑] {x x' s s'' : 𝓑}
    {g : x' ⟶ x} {f : x ⟶ s} {i : x' ⟶ s''} {k : s'' ⟶ s} (b : g ≫ f ≅ i ≫ k) :
    Bicategory.whiskerRightIso (Bicategory.leftUnitor g) f ≪≫ b =
      (Bicategory.associator (𝟙 x') g f ≪≫
        Bicategory.whiskerLeftIso (𝟙 x') (b ≪≫ (Bicategory.rightUnitor (i ≫ k)).symm) ≪≫
        (Bicategory.associator (𝟙 x') (i ≫ k) (𝟙 s)).symm ≪≫
        Bicategory.whiskerRightIso (Bicategory.leftUnitor (i ≫ k)) (𝟙 s) ≪≫
        Bicategory.associator i k (𝟙 s)) ≪≫
      Bicategory.whiskerLeftIso i (Bicategory.rightUnitor k) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    Iso.symm_hom]
  bicategory

attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- Descending to the uncut target and changing base along clutching
gives the cotangent map of the original comparison square. -/
theorem bigJFixed_descent_clutch
    {X Q C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hQ : IsDeligneMumford Q)
    (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (g : St X ⟶ St C) (q : St Q ⟶ St D) (γ : St D ⟶ St C) (τ : St Q ⟶ St X)
    (c : τ ≫ g ≅ q ≫ γ)
    (A : RelativeDmCotangentPresentation g) (G : RelativeDmCotangentPresentation (q ≫ γ))
    (R : RelativeDmCotangentPresentation q)
    (P : RelativeDmCotangentPresentationMap (X := Q) (S := C) (X' := Q) (S' := D)
      G R (𝟙 _) γ (Bicategory.leftUnitor (q ≫ γ))) :
    (RelativeDmCotangentDescent hX hQ hC hC g (q ≫ γ) τ (𝟙 _)
      (c ≪≫ (Bicategory.rightUnitor (q ≫ γ)).symm) A G).val ≫
        relativeDmCotangentChangeBaseMap γ _ P hQ hD hC =
      (RelativeDmCotangentDescent hX hQ hC hD g q τ γ c A R).val := by
  rw [relativeDmCotangentChangeBaseMap_eq_descent γ _ P hQ hD hC]
  exact (relativeDmCotangentDescent_comp_rightId hX hQ hC hC hD).trans
    (relativeDmCotangentDescent_val_transport hX hQ hC hD (Bicategory.leftUnitor τ)
      (Bicategory.rightUnitor γ) (bigJFixed_descent_clutch_cell c)).symm

end HodgeAtoms.Stack
