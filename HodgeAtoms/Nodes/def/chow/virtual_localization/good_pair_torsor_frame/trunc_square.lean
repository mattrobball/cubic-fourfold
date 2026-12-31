module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_restriction

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_arrow

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "tr(" Z ")" =>
  (DerivedCategory.TStructure.t (C := DifferentialStackModules Z)).truncGE (-1)
variable {S : Scheme.{u}} {X L F : StackInGroupoids.{u}}
  (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
  (hS : IsAlgebraicStack (schemeStack S))
  {x : St X ⟶ St (schemeStack S)} {l : St L ⟶ St (schemeStack S)} {f : St F ⟶ St (schemeStack S)}
  (j : StackInGroupoids.Hom F L) (i : StackInGroupoids.Hom L X) (m : StackInGroupoids.Hom F X)
  (c : Cell(F, X; j.vcomp i, m))
  (ci : i ≫ x ≅ l ≫ 𝟙 (St (schemeStack S))) (cj : j ≫ l ≅ f ≫ 𝟙 (St (schemeStack S)))
  (cm : m ≫ x ≅ f ≫ 𝟙 (St (schemeStack S)))
  (A : RelativeDmCotangentPresentation x) (B : RelativeDmCotangentPresentation l)
  (C : RelativeDmCotangentPresentation f)

include cm in
/-- The comparison of two iterated pullbacks respects the truncated obstruction arrows, including
an identification of the intermediate obstruction complex on the first path. -/
theorem truncatedArrow_restrict_square {E : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ tr(X).obj (A.cotangentObject hX hS))
    {V : DerivedCategory (DifferentialStackModules L)}
    (e : V ≅ (@dmStackDerivedPullback X L i hX hL (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).obj E)
    {Z : StackInGroupoids.{u}} (hZ : IsDeligneMumford Z)
    {z : St Z ⟶ St (schemeStack S)} (D : RelativeDmCotangentPresentation z)
    (w : StackInGroupoids.Hom F Z) (g : StackInGroupoids.Hom Z X)
    (cg : g ≫ x ≅ z ≫ 𝟙 (St (schemeStack S))) (cw : w ≫ z ≅ f ≫ 𝟙 (St (schemeStack S)))
    (d : Cell(F, X; w.vcomp g, m)) :
    let left := restrictionComparison j i m c hX hL hF E ≪≫
      (@dmStackDerivedPullback L F j hL hF (smallEtaleHasDerivedCategory _) (smallEtaleHasDerivedCategory _)).mapIso e.symm
    let right := restrictionComparison w g m d hX hZ hF E
    (left.symm ≪≫ right).hom ≫ restrictTruncatedArrow hZ hF hS w cw D C
        (restrictTruncatedArrow hX hZ hS g cg A D φ) =
      restrictTruncatedArrow hL hF hS j cj B C
        (e.hom ≫ restrictTruncatedArrow hX hL hS i ci A B φ) := by
  intro left right
  have h := truncatedArrow_restrict_twice hX hZ hF hS w g m d cg cw cm A D C φ
  have he : left.hom ≫ (dmStackDerivedPullback j hL hF).map e.hom =
      𝟙 _ ≫ (restrictionComparison j i m c hX hL hF E).hom := by
    simp [left, ← Functor.map_comp]
  have h' := truncatedArrow_restrict_summand hX hL hF hS j i m c ci cj cm A B C φ e.hom
    (𝟙 _) left.hom he
  rw [Category.id_comp] at h'
  apply (cancel_epi left.hom).mp
  rw [Iso.trans_hom left.symm right, Iso.symm_hom, Category.assoc left.inv, Iso.hom_inv_id_assoc]
  simp only [restrictTruncatedArrow_eq]
  exact h.trans h'.symm

end HodgeAtoms
