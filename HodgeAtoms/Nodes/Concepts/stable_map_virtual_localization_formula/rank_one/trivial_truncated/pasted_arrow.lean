module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pulled_back_marking
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The obstruction arrow of a pulled back theory along a further map
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The formal step: naturality of the two comparisons and the pasting of the cotangent maps. -/
private theorem pasted_formal {C : Type*} [Category C] {A A' A'' A₀ L' L'' L₀ Y Y₁ : C}
    (i : A ≅ A') (c : A'' ≅ A') (d : A₀ ≅ A'') (cL : L'' ≅ L') (dL : L₀ ≅ L'')
    {φ₁ : A ⟶ Y₁} {φ' : A' ⟶ L'} {φ'' : A'' ⟶ L''} {φ₀ : A₀ ⟶ L₀} {x : L' ⟶ Y₁}
    {y : Y₁ ⟶ Y} {z : L'' ⟶ Y} {z₀ : L₀ ⟶ Y}
    (hb : i.inv ≫ φ₁ = φ' ≫ x) (hc : z = cL.hom ≫ x ≫ y) (hz : dL.hom ≫ z = z₀)
    (hn : φ'' ≫ cL.hom = c.hom ≫ φ') (ht : φ₀ ≫ dL.hom = d.hom ≫ φ'') :
    φ₁ ≫ y = (i.hom ≫ c.inv ≫ d.inv) ≫ φ₀ ≫ z₀ := by
  have e₁ : φ₁ = i.hom ≫ φ' ≫ x := by rw [← hb, Iso.hom_inv_id_assoc]
  have e₂ : φ₀ ≫ z₀ = d.hom ≫ c.hom ≫ φ' ≫ x ≫ y := by
    rw [← hz, reassoc_of% ht, hc, reassoc_of% hn]
  rw [e₁, e₂]
  simp

/-- Let `E₁` be the pullback of an obstruction theory `E` along a square, and let a further square
be given. The arrow of `E₁`, pulled back along the further square, is the arrow of `E` pulled back
along any square isomorphic to the composite one. -/
theorem pulledBackArrow_comp {X B X₁ B₁ P U : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X B} {f₁ : StackInGroupoids.Hom X₁ B₁}
    (u : StackInGroupoids.Hom P U)
    {hX : IsDeligneMumford X} {hX₁ : IsDeligneMumford X₁} (hP : IsDeligneMumford P)
    {hB : IsAlgebraicStack B} {hB₁ : IsAlgebraicStack B₁} (hU : IsAlgebraicStack U)
    (E : RelativePerfectObstructionTheory f hX hB)
    (E₁ : RelativePerfectObstructionTheory f₁ hX₁ hB₁)
    {g : StackInGroupoids.Hom X₁ X} {h : StackInGroupoids.Hom B₁ B}
    {e : (g ≫ f : X₁.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f₁ ≫ h}
    (b : E.Pullback E₁ g h e)
    (k : StackInGroupoids.Hom P X₁) (l : StackInGroupoids.Hom U B₁)
    (e₁ : (k ≫ f₁ : P.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor) ≅ u ≫ l)
    (p : StackInGroupoids.Hom P X) (t : StackInGroupoids.Hom U B)
    (e' : (p ≫ f : P.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ u ≫ t)
    (lam : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory p (k.vcomp g))
    (β : @Iso (U.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (l.vcomp h) t)
    (hcell : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) lam f ≪≫
        ((Bicategory.associator (B := SchPseudofunctor.{u}) k g f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) k f₁ h).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₁ h ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) u l h) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u β) = e')
    (C : RelativeDmCotangentPresentation u) :
    (dmStackDerivedPullback k hX₁ hP).map E₁.morphism ≫
        (RelativeDmCotangentDescent hX₁ hP hB₁ hU f₁ u k l e₁ E₁.presentation C).val =
      (pulledBackMarking k g p hX hX₁ hP lam b.comparison.symm).hom ≫
        (dmStackDerivedPullback p hX hP).map E.morphism ≫
        (RelativeDmCotangentDescent hX hP hB hU f u p t e' E.presentation C).val := by
  rw [pulledBackMarking_hom]
  refine pasted_formal ((dmStackDerivedPullback k hX₁ hP).mapIso b.comparison.symm)
    ((dmDerivedPullbackCompIso g k hX hX₁ hP).app _)
    ((dmEtaleDerivedTwoMorphism hX hP lam).app _)
    ((dmDerivedPullbackCompIso g k hX hX₁ hP).app _)
    ((dmEtaleDerivedTwoMorphism hX hP lam).app _)
    (φ' := (dmStackDerivedPullback k hX₁ hP).map ((dmStackDerivedPullback g hX hX₁).map E.morphism))
    (φ'' := (dmStackDerivedPullback (k.vcomp g) hX hP).map E.morphism)
    (x := (dmStackDerivedPullback k hX₁ hP).map
      (RelativeDmCotangentDescent hX hX₁ hB hB₁ f f₁ g h e E.presentation E₁.presentation).val)
    (z := (RelativeDmCotangentDescent hX hP hB hU f u (k ≫ g) t
      ((Bicategory.associator (B := SchPseudofunctor.{u}) k g f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) k f₁ h).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e₁ h ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) u l h) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u β) E.presentation C).val)
    ?_ ?_ ?_ ?_ ?_
  · refine ((dmStackDerivedPullback k hX₁ hP).map_comp b.comparison.hom E₁.morphism).symm.trans ?_
    rw [b.commutes, Functor.map_comp]
  · refine (relativeDmCotangentDescent_val_congr_bottom _ _ _ E.presentation C hX hP hB hU
      (β := β) rfl).symm.trans ?_
    exact relativeDmCotangentDescent_comp hX hX₁ hP hB hB₁ hU (e := e) (e' := e₁)
      E.presentation E₁.presentation C
  · exact relativeDmCotangentDescent_val_congr_left _ _ _ E.presentation C hX hP hB hU
      (α := lam) hcell
  · exact (dmDerivedPullbackCompIso g k hX hX₁ hP).hom.naturality E.morphism
  · exact (dmEtaleDerivedTwoMorphism hX hP lam).hom.naturality E.morphism

end HodgeAtoms
