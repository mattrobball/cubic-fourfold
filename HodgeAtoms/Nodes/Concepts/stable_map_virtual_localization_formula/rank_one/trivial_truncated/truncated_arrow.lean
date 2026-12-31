module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pulled_back_marking
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pasted_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_theory

/-!
# The truncated obstruction arrow of a pulled back theory on a cover
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Changing the object on `X` by an isomorphism changes the comparison on the cover by the
pullback of that isomorphism. -/
theorem pulledBackMarking_trans_mapIso {P Z X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P Z) (π : StackInGroupoids.Hom Z X) (p : StackInGroupoids.Hom P X)
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
    (lam : @Iso (P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory p (q.vcomp π))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {K K' : DerivedCategory (DifferentialStackModules X)}
    (m : E ≅ (dmStackDerivedPullback π hX hZ).obj K) (κ : K ≅ K') :
    (pulledBackMarking q π p hX hZ hP lam
        (m ≪≫ (dmStackDerivedPullback π hX hZ).mapIso κ)).hom =
      (pulledBackMarking q π p hX hZ hP lam m).hom ≫ (dmStackDerivedPullback p hX hP).map κ.hom := by
  have h₁ : (dmStackDerivedPullback q hZ hP).map ((dmStackDerivedPullback π hX hZ).map κ.hom) ≫
      (dmDerivedPullbackCompIso π q hX hZ hP).inv.app K' =
      (dmDerivedPullbackCompIso π q hX hZ hP).inv.app K ≫
        (dmStackDerivedPullback (q.vcomp π) hX hP).map κ.hom :=
    (dmDerivedPullbackCompIso π q hX hZ hP).inv.naturality κ.hom
  have h₂ : (dmStackDerivedPullback (q.vcomp π) hX hP).map κ.hom ≫
      (dmEtaleDerivedTwoMorphism hX hP lam).inv.app K' =
      (dmEtaleDerivedTwoMorphism hX hP lam).inv.app K ≫
        (dmStackDerivedPullback p hX hP).map κ.hom :=
    (dmEtaleDerivedTwoMorphism hX hP lam).inv.naturality κ.hom
  rw [pulledBackMarking_hom, pulledBackMarking_hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- The formal step for truncated arrows. -/
private theorem truncated_formal {C : Type*} [Category C] {A A₀ K L Y Y₁ TL TY : C}
    {x : A ⟶ Y₁} {y : Y₁ ⟶ Y} {π : Y ⟶ TY} {M : A ⟶ A₀} {M' : A ⟶ K} {τ : K ⟶ TL}
    {m : TL ⟶ TY} {φ : A₀ ⟶ L} {c : L ⟶ Y} {κ : A₀ ⟶ K} {φ' : K ⟶ L} {πL : L ⟶ TL}
    (H : x ≫ y = M ≫ φ ≫ c) (hM : M' = M ≫ κ) (hτ : τ = φ' ≫ πL) (hκ : κ ≫ φ' = φ)
    (hn : πL ≫ m = c ≫ π) : x ≫ y ≫ π = M' ≫ τ ≫ m := by
  rw [← Category.assoc, H, hM, hτ, ← hκ]
  simp only [Category.assoc]
  rw [hn]

/-- The truncated form of `pulledBackArrow_comp`: an arrow `ψ` to the truncated cotangent complex
which is the truncation of the arrow of `E` gives, on the cover, the truncation of the arrow of a
pullback of `E`. -/
theorem truncatedArrow_comp {X B X₁ B₁ P U : StackInGroupoids.{u}}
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
    (C : RelativeDmCotangentPresentation u)
    {K : DerivedCategory (DifferentialStackModules X)}
    (κ : DerivedCategory.Q.obj E.resolution ≅ K)
    (ψ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (E.presentation.cotangentObject hX hB))
    (hψ : κ.hom ≫ ψ = E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _) :
    (dmStackDerivedPullback k hX₁ hP).map E₁.morphism ≫
        (RelativeDmCotangentDescent hX₁ hP hB₁ hU f₁ u k l e₁ E₁.presentation C).val ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
      (pulledBackMarking k g p hX hX₁ hP lam
          (b.comparison.symm ≪≫ (dmStackDerivedPullback g hX hX₁).mapIso κ)).hom ≫
        dmTruncatedPullback p hX hP ψ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent hX hP hB hU f u p t e' E.presentation C).val := by
  have hψ' : ψ = (κ.inv ≫ E.morphism) ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ :=
    (Iso.eq_inv_comp κ).mpr hψ |>.trans (Category.assoc _ _ _).symm
  subst hψ'
  refine truncated_formal
    (pulledBackArrow_comp u hP hU E E₁ b k l e₁ p t e' lam β hcell C)
    (pulledBackMarking_trans_mapIso k g p hX hX₁ hP lam b.comparison.symm κ)
    (dmTruncatedPullback_comp_truncGEπ p hX hP (κ.inv ≫ E.morphism)) ?_
    ((DerivedCategory.TStructure.t.truncGEπ (-1)).naturality
      (RelativeDmCotangentDescent hX hP hB hU f u p t e' E.presentation C).val).symm
  rw [← Functor.map_comp, Iso.hom_inv_id_assoc]

end HodgeAtoms
