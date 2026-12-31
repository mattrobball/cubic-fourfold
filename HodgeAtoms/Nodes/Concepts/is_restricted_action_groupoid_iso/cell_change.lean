module

public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# Restricted descent isomorphisms for different maps and cells

Changing the map between the action products along a 2-cell does not change the restricted
descent isomorphism. Changing the action cell by an automorphism that comes from the source of the
restriction does not change it either, when the unit law holds before and after the change.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Two composites through isomorphic middle terms agree when the outer isomorphisms differ by the
comparison of the middle terms. -/
theorem comp_eq_of_middle_change {C : Type*} [Category* C] {A B B' D D' E : C}
    (P₁ : A ≅ B) (P₂ : A ≅ B') (s : B ⟶ B') (x : B ⟶ D) (y : B' ⟶ D') (t : D ⟶ D')
    (Q₁ : E ≅ D) (Q₂ : E ≅ D') (hP : P₂.hom = P₁.hom ≫ s) (hQ : Q₂.hom = Q₁.hom ≫ t)
    (hn : x ≫ t = s ≫ y) : P₂.hom ≫ y ≫ Q₂.inv = P₁.hom ≫ x ≫ Q₁.inv := by
  rw [← cancel_mono Q₂.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hP, hQ, Iso.inv_hom_id_assoc, hn, Category.assoc]

section

variable {F X TF TX : StackInGroupoids.{u}}
  (i : StackInGroupoids.Hom F X)
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hTX : IsDeligneMumford TX)
  (hTF : IsDeligneMumford TF)

/-- The derived pullback square of a cell followed by a 2-cell between the maps to the product. -/
theorem dmDerivedPullbackSquareOfTwoCell_whiskerRight
    {q' : StackInGroupoids.Hom TF F} (q : StackInGroupoids.Hom TX X)
    {h₁ h₂ : StackInGroupoids.Hom TF TX} (s : Cell(TF, TX; h₁, h₂))
    (c : Cell(TF, X; q'.vcomp i, h₁.vcomp q)) (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell i q' q h₂
        (c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s q) hX hF hTX hTF).hom.app K =
      (dmDerivedPullbackSquareOfTwoCell i q' q h₁ c hX hF hTX hTF).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hTX hTF s).hom.app ((dmStackDerivedPullback q hX hTX).obj K) := by
  have hw := dmDerivedPullbackCompIso_whiskerRight_app hX hTX hTF q s K
  rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmDerivedPullbackSquareOfTwoCell_hom_app,
    dmEtaleDerivedTwoMorphism_trans_app]
  simp only [Category.assoc]
  exact congrArg (fun z => (dmDerivedPullbackCompIso i q' hX hF hTF).inv.app K ≫
    (dmEtaleDerivedTwoMorphism hX hTF c).hom.app K ≫ z) hw

/-- The restricted descent isomorphism does not change when the map between the action products
and both cells are changed along a 2-cell. -/
theorem fixedObstructionDescentIso_change_map
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    {h₁ h₂ : StackInGroupoids.Hom TF TX} (s : Cell(TF, TX; h₁, h₂))
    (before : Cell(TF, X; p'.vcomp i, h₁.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h₁.vcomp a))
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) :
    fixedObstructionDescentIso i h₂ p a p' a'
        (before ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p)
        (after ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s a) hX hF hTX hTF K δ =
      fixedObstructionDescentIso i h₁ p a p' a' before after hX hF hTX hTF K δ := by
  rw [fixedObstructionDescentIso_def, fixedObstructionDescentIso_def]
  apply Iso.ext
  exact comp_eq_of_middle_change
    ((dmDerivedPullbackSquareOfTwoCell i p' p h₁ before hX hF hTX hTF).app K)
    ((dmDerivedPullbackSquareOfTwoCell i p' p h₂
      (before ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p) hX hF hTX hTF).app K)
    ((dmEtaleDerivedTwoMorphism hTX hTF s).hom.app _)
    ((dmStackDerivedPullback h₁ hTX hTF).map δ.hom) ((dmStackDerivedPullback h₂ hTX hTF).map δ.hom)
    ((dmEtaleDerivedTwoMorphism hTX hTF s).hom.app _)
    ((dmDerivedPullbackSquareOfTwoCell i a' a h₁ after hX hF hTX hTF).app K)
    ((dmDerivedPullbackSquareOfTwoCell i a' a h₂
      (after ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s a) hX hF hTX hTF).app K)
    (dmDerivedPullbackSquareOfTwoCell_whiskerRight i hX hF hTX hTF p s before K)
    (dmDerivedPullbackSquareOfTwoCell_whiskerRight i hX hF hTX hTF a s after K)
    ((dmEtaleDerivedTwoMorphism hTX hTF s).hom.naturality δ.hom)

/-- The derived pullback square of a cell preceded by an automorphism of the restriction map. -/
theorem dmDerivedPullbackSquareOfTwoCell_whiskerLeft
    (q' : StackInGroupoids.Hom TF F) (q : StackInGroupoids.Hom TX X)
    (h : StackInGroupoids.Hom TF TX) (g : Cell(F, X; i, i))
    (c : Cell(TF, X; q'.vcomp i, h.vcomp q)) (K : DerivedCategory (DifferentialStackModules X)) :
    (dmDerivedPullbackSquareOfTwoCell i q' q h
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' g ≪≫ c) hX hF hTX hTF).hom.app K =
      (dmStackDerivedPullback q' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K) ≫
        (dmDerivedPullbackSquareOfTwoCell i q' q h c hX hF hTX hTF).hom.app K := by
  have hw := dmDerivedPullbackCompIso_whiskerLeft_app hX hF hTF q' g K
  have hw' : (dmDerivedPullbackCompIso i q' hX hF hTF).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hTF
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' g)).hom.app K =
      (dmStackDerivedPullback q' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K) ≫
        (dmDerivedPullbackCompIso i q' hX hF hTF).inv.app K :=
    ((Iso.inv_comp_eq ((dmDerivedPullbackCompIso i q' hX hF hTF).app K)).mpr
      ((Iso.eq_comp_inv ((dmDerivedPullbackCompIso i q' hX hF hTF).app K)).mpr hw |>.trans
        (Category.assoc _ _ _)))
  rw [dmDerivedPullbackSquareOfTwoCell_hom_app, dmDerivedPullbackSquareOfTwoCell_hom_app,
    dmEtaleDerivedTwoMorphism_trans_app]
  exact (congrArg (fun z => (dmDerivedPullbackCompIso i q' hX hF hTF).inv.app K ≫ z)
    (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ (dmEtaleDerivedTwoMorphism hX hTF c).hom.app K ≫
        (dmDerivedPullbackCompIso q h hX hTX hTF).hom.app K) hw').trans (Category.assoc _ _ _)))

/-- Changing the action cell by an automorphism of the restriction map changes the restricted
descent isomorphism by the pullback of the automorphism that it gives. -/
theorem fixedObstructionDescentIso_change_after
    (h : StackInGroupoids.Hom TF TX) (p a : StackInGroupoids.Hom TX X)
    (p' a' : StackInGroupoids.Hom TF F) (g : Cell(F, X; i, i))
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) :
    (fixedObstructionDescentIso i h p a p' a' before
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ after) hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K) =
      (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ).hom := by
  have hs := dmDerivedPullbackSquareOfTwoCell_whiskerLeft i hX hF hTX hTF a' a h g after K
  have hs' : ((dmDerivedPullbackSquareOfTwoCell i a' a h
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ after)
          hX hF hTX hTF).app K).inv ≫
        (dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K) =
      ((dmDerivedPullbackSquareOfTwoCell i a' a h after hX hF hTX hTF).app K).inv :=
    (Iso.inv_comp_eq _).mpr ((Iso.eq_comp_inv _).mpr hs.symm)
  rw [fixedObstructionDescentIso_def, fixedObstructionDescentIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [hs']

/-- If a restricted descent isomorphism and the one with the action cell changed by an automorphism
of the restriction map have the same pullback along a section of the action map, they are equal. -/
theorem fixedObstructionDescentIso_eq_of_section
    (h : StackInGroupoids.Hom TF TX) (p a : StackInGroupoids.Hom TX X)
    (p' a' : StackInGroupoids.Hom TF F) {w : StackInGroupoids.Hom F TF}
    (Ea : w.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (g : Cell(F, X; i, i))
    (before : Cell(TF, X; p'.vcomp i, h.vcomp p)) (after : Cell(TF, X; a'.vcomp i, h.vcomp a))
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hw : (dmStackDerivedPullback w hTF hF).mapIso
        (fixedObstructionDescentIso i h p a p' a' before
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ after)
          hX hF hTX hTF K δ) =
      (dmStackDerivedPullback w hTF hF).mapIso
        (fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ)) :
    fixedObstructionDescentIso i h p a p' a' before
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ after) hX hF hTX hTF K δ =
      fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ := by
  have hc := fixedObstructionDescentIso_change_after i hX hF hTX hTF h p a p' a' g before after K δ
  have h1 := congrArg (dmStackDerivedPullback w hTF hF).map hc
  rw [Functor.map_comp] at h1
  have h2 := congrArg Iso.hom hw
  simp only [Functor.mapIso_hom] at h2
  rw [← h2] at h1
  have h3 : (dmStackDerivedPullback w hTF hF).map
      ((dmStackDerivedPullback a' hF hTF).map ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K)) =
        𝟙 _ :=
    (cancel_epi ((dmStackDerivedPullback w hTF hF).mapIso (fixedObstructionDescentIso i h p a p' a'
      before (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' g ≪≫ after)
      hX hF hTX hTF K δ)).hom).mp (h1.trans (Category.comp_id _).symm)
  have h4 := dmDerivedPullbackSectionIso_naturality hF hTF Ea
    ((dmEtaleDerivedTwoMorphism hX hF g).hom.app K)
  rw [h3, Category.id_comp] at h4
  have h5 : (dmEtaleDerivedTwoMorphism hX hF g).hom.app K = 𝟙 _ :=
    (cancel_epi (dmDerivedPullbackSectionIso hF hTF Ea
      ((dmStackDerivedPullback i hX hF).obj K)).hom).mp (h4.symm.trans (Category.comp_id _).symm)
  rw [h5, CategoryTheory.Functor.map_id, Category.comp_id] at hc
  exact Iso.ext hc

end

end HodgeAtoms
