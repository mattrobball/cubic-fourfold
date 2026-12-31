module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

/-!
# Restricting a truncated obstruction arrow in two steps

Let `F ⟶ L ⟶ X` be maps of Deligne-Mumford stacks over a scheme. A morphism from a complex on `X` to
the truncated cotangent complex of `X` restricts to `L` and to `F`. Restricting to `L` and then to `F`
agrees with restricting to `F` directly.
-/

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

/-- For maps `F ⟶ L ⟶ X` of Deligne-Mumford stacks over an algebraic stack `D`, the cotangent
comparisons compose to the one of a map `F ⟶ X` isomorphic to the composite over `D`. -/
theorem relativeDmCotangentDescent_comp_of_iso {X L F D : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
    (hD : IsAlgebraicStack D) {x : St X ⟶ St D} {l : St L ⟶ St D} {f : St F ⟶ St D}
    (j : St F ⟶ St L) (i : St L ⟶ St X) (m : St F ⟶ St X) (α : m ≅ j ≫ i)
    (ci : i ≫ x ≅ l ≫ 𝟙 (St D)) (cj : j ≫ l ≅ f ≫ 𝟙 (St D)) (cm : m ≫ x ≅ f ≫ 𝟙 (St D))
    (hc : Bicategory.whiskerRightIso α x ≪≫
      (((Bicategory.associator j i x) ≪≫ Bicategory.whiskerLeftIso j ci ≪≫
        (Bicategory.associator j l (𝟙 (St D))).symm ≪≫
        Bicategory.whiskerRightIso cj (𝟙 (St D)) ≪≫
        Bicategory.associator f (𝟙 (St D)) (𝟙 (St D))) ≪≫
        Bicategory.whiskerLeftIso f (Bicategory.leftUnitor (𝟙 (St D)))) = cm)
    (A : RelativeDmCotangentPresentation x) (B : RelativeDmCotangentPresentation l)
    (C : RelativeDmCotangentPresentation f) :
    (dmEtaleDerivedTwoMorphism hX hF α).hom.app (A.cotangentObject hX hD) ≫
        (dmDerivedPullbackCompIso i j hX hL hF).hom.app (A.cotangentObject hX hD) ≫
        (dmStackDerivedPullback j hL hF).map
          (RelativeDmCotangentDescent hX hL hD hD x l i (𝟙 (St D)) ci A B).val ≫
        (RelativeDmCotangentDescent hL hF hD hD l f j (𝟙 (St D)) cj B C).val =
      (RelativeDmCotangentDescent hX hF hD hD x f m (𝟙 (St D)) cm A C).val := by
  rw [← relativeDmCotangentDescent_comp hX hL hF hD hD hD (e := ci) (e' := cj) A B C]
  refine (congrArg (_ ≫ ·) (relativeDmCotangentDescent_val_congr_bottom _ _ _ A C hX hF hD hD
    (β := Bicategory.leftUnitor (𝟙 (St D))) rfl)).trans ?_
  exact relativeDmCotangentDescent_val_congr_left _ _ _ A C hX hF hD hD (α := α) hc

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

/-- The cotangent comparisons of `F ⟶ L ⟶ X` over a scheme compose to the one of `F ⟶ X`. -/
theorem relativeDmCotangentDescent_restrictionComparison :
    (restrictionComparison j i m c hX hL hF (A.cotangentObject hX hS)).hom ≫
        (dmStackDerivedPullback j hL hF).map
          (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 _) ci A B).val ≫
          (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 _) cj B C).val =
      (RelativeDmCotangentDescent hX hF hS hS x f m (𝟙 _) cm A C).val := by
  rw [restrictionComparison_hom]
  refine (Category.assoc _ _ _).trans ?_
  exact relativeDmCotangentDescent_comp_of_iso hX hL hF hS j i m c.symm ci cj cm
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) A B C

/-- Restricting a morphism to the truncated cotangent complex from `X` to `L` and then to `F` agrees
with restricting it to `F`. -/
theorem truncatedArrow_restrict_twice {E : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ tr(X).obj (A.cotangentObject hX hS)) :
    (restrictionComparison j i m c hX hL hF E).hom ≫
        dmTruncatedPullback j hL hF (dmTruncatedPullback i hX hL φ ≫
          tr(L).map (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 _) ci A B).val) ≫
        tr(F).map (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 _) cj B C).val =
      dmTruncatedPullback m hX hF φ ≫
        tr(F).map (RelativeDmCotangentDescent hX hF hS hS x f m (𝟙 _) cm A C).val := by
  have h₁ := dmTruncatedPullback_comp_map j hL hF (dmTruncatedPullback i hX hL φ)
    (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 _) ci A B).val
  have h₂ := dmTruncatedPullback_comp_pullback i j m hX hL hF
    ((dmEtaleDerivedTwoMorphism hX hF c.symm).hom ≫ (dmDerivedPullbackCompIso i j hX hL hF).hom) φ
  have h₃ := congrArg tr(F).map
    (relativeDmCotangentDescent_restrictionComparison hX hL hF hS j i m c ci cj cm A B C)
  have hE : (restrictionComparison j i m c hX hL hF E).hom =
      ((dmEtaleDerivedTwoMorphism hX hF c.symm).hom ≫
        (dmDerivedPullbackCompIso i j hX hL hF).hom).app E := restrictionComparison_hom ..
  have hA : (restrictionComparison j i m c hX hL hF (A.cotangentObject hX hS)).hom =
      ((dmEtaleDerivedTwoMorphism hX hF c.symm).hom ≫
        (dmDerivedPullbackCompIso i j hX hL hF).hom).app _ := restrictionComparison_hom ..
  rw [hE, h₁]
  rw [hA, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h₃
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₃)

/-- A map of summands compatible with the inclusions is compatible with the restricted arrows. -/
theorem truncatedArrow_restrict_summand {E : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ tr(X).obj (A.cotangentObject hX hS))
    {V : DerivedCategory (DifferentialStackModules L)}
    {W : DerivedCategory (DifferentialStackModules F)}
    (v : V ⟶ (dmStackDerivedPullback i hX hL).obj E)
    (w : W ⟶ (dmStackDerivedPullback m hX hF).obj E)
    (κ : W ⟶ (dmStackDerivedPullback j hL hF).obj V)
    (hκ : κ ≫ (dmStackDerivedPullback j hL hF).map v =
      w ≫ (restrictionComparison j i m c hX hL hF E).hom) :
    κ ≫ dmTruncatedPullback j hL hF (v ≫ dmTruncatedPullback i hX hL φ ≫
          tr(L).map (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 _) ci A B).val) ≫
        tr(F).map (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 _) cj B C).val =
      w ≫ dmTruncatedPullback m hX hF φ ≫
        tr(F).map (RelativeDmCotangentDescent hX hF hS hS x f m (𝟙 _) cm A C).val := by
  have h := truncatedArrow_restrict_twice hX hL hF hS j i m c ci cj cm A B C φ
  rw [dmTruncatedPullback_comp_left, ← h, Category.assoc, reassoc_of% hκ]

/-- A map of summands compatible with the inclusions is compatible with the restricted arrows, when
the inclusion over the middle stack is written as a composite. -/
theorem truncatedArrow_restrict_summand_comp {E : DerivedCategory (DifferentialStackModules X)}
    (φ : E ⟶ tr(X).obj (A.cotangentObject hX hS))
    {V V' : DerivedCategory (DifferentialStackModules L)}
    {W : DerivedCategory (DifferentialStackModules F)}
    (v : V ⟶ V') (e : V' ⟶ (dmStackDerivedPullback i hX hL).obj E)
    (w : W ⟶ (dmStackDerivedPullback m hX hF).obj E)
    (κ : W ⟶ (dmStackDerivedPullback j hL hF).obj V)
    (hκ : κ ≫ (dmStackDerivedPullback j hL hF).map (v ≫ e) =
      w ≫ (restrictionComparison j i m c hX hL hF E).hom) :
    κ ≫ dmTruncatedPullback j hL hF (v ≫ e ≫ dmTruncatedPullback i hX hL φ ≫
          tr(L).map (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 _) ci A B).val) ≫
        tr(F).map (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 _) cj B C).val =
      w ≫ dmTruncatedPullback m hX hF φ ≫
        tr(F).map (RelativeDmCotangentDescent hX hF hS hS x f m (𝟙 _) cm A C).val := by
  rw [← truncatedArrow_restrict_summand hX hL hF hS j i m c ci cj cm A B C φ (v ≫ e) w κ hκ,
    Category.assoc v e]

end HodgeAtoms
