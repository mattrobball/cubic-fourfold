module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The comparison on a cover of an object pulled back from below

An object on `Z` which is the pullback of an object on `X` along `π : Z ⟶ X` is, on a cover
`q : P ⟶ Z`, the pullback of that object along any map `P ⟶ X` isomorphic to `q` followed by `π`.
Its two pullbacks to an overlap are compared by the evident 2-cell.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The formal step for one face. -/
private theorem face_formal {C : Type*} [Category C] {V V₁ V₂ V₃ V₄ V₅ V₆ : C}
    (cq : V₁ ≅ V) (cπ : V₂ ≅ V₁) (c₃ : V₃ ≅ V₄) (c₄ : V₄ ≅ V) (c₅ : V₅ ≅ V₆)
    {asc : V₂ ⟶ V₃} {two : V₃ ⟶ V₅} {t : V₄ ⟶ V₆}
    (h₁ : two ≫ c₅.hom = c₃.hom ≫ t) (h₂ : asc ≫ c₃.hom ≫ c₄.hom = cπ.hom ≫ cq.hom) :
    c₄.inv ≫ t ≫ c₅.inv = cq.inv ≫ cπ.inv ≫ asc ≫ two := by
  have e₁ : t ≫ c₅.inv = c₃.inv ≫ two := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have e₂ : asc = cπ.hom ≫ cq.hom ≫ c₄.inv ≫ c₃.inv := by
    rw [← Category.assoc cπ.hom, ← h₂]
    simp
  rw [e₁, e₂]
  simp

/-- The formal step for the overlap. -/
private theorem overlap_formal {C : Type*} [Category C] {V V₁ V₂ W W₁ W₂ Y : C}
    (cq : V₁ ≅ V) (cπ : V₂ ≅ V₁) (dq : W₁ ≅ W) (dπ : W₂ ≅ W₁)
    {w : V₂ ⟶ W₂} {t : V₁ ⟶ W₁} {z : W₂ ⟶ Y} (h : w ≫ dπ.hom = cπ.hom ≫ t) :
    cq.inv ≫ cπ.inv ≫ w ≫ z = (cq.inv ≫ t ≫ dq.hom) ≫ dq.inv ≫ dπ.inv ≫ z := by
  have e : w = cπ.hom ≫ t ≫ dπ.inv := by
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  simp

/-- The inverse of the isomorphism given by a 2-cell is given by the inverse 2-cell. -/
theorem dmEtaleDerivedTwoMorphism_inv_app {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) {f g : StackInGroupoids.Hom Y X}
    (c : Cell(Y, X; f, g)) (K : DerivedCategory (DifferentialStackModules X)) :
    (dmEtaleDerivedTwoMorphism hX hY c).inv.app K =
      (dmEtaleDerivedTwoMorphism hX hY c.symm).hom.app K := by
  have h : (dmEtaleDerivedTwoMorphism hX hY c).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hX hY c.symm).hom.app K = 𝟙 _ := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, Iso.self_symm_id, dmEtaleDerivedTwoMorphism_refl_app]
  exact (cancel_epi ((dmEtaleDerivedTwoMorphism hX hY c).hom.app K)).mp
    ((Iso.hom_inv_id_app (dmEtaleDerivedTwoMorphism hX hY c) K).trans h.symm)

section Face

variable {R P Z X : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
  (π : StackInGroupoids.Hom Z X) (p : StackInGroupoids.Hom P X)
  (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
  (hR : IsDeligneMumford R)

/-- The comparison on a cover of an object pulled back from `X` along `π`. -/
noncomputable def pulledBackMarking (lam : Cell(P, X; p, q.vcomp π))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {K : DerivedCategory (DifferentialStackModules X)}
    (m : E ≅ (dmStackDerivedPullback π hX hZ).obj K) :
    (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj K :=
  (dmStackDerivedPullback q hZ hP).mapIso m ≪≫
    ((dmDerivedPullbackCompIso π q hX hZ hP).app K).symm ≪≫
    ((dmEtaleDerivedTwoMorphism hX hP lam).app K).symm

/-- The comparison is the pulled back identification followed by the composition isomorphism and
the inverse of the given 2-cell. -/
theorem pulledBackMarking_hom (lam : Cell(P, X; p, q.vcomp π))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {K : DerivedCategory (DifferentialStackModules X)}
    (m : E ≅ (dmStackDerivedPullback π hX hZ).obj K) :
    (pulledBackMarking q π p hX hZ hP lam m).hom =
      (dmStackDerivedPullback q hZ hP).map m.hom ≫
        (dmDerivedPullbackCompIso π q hX hZ hP).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hP lam).inv.app K := by
  simp only [pulledBackMarking, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]

/-- Pulled back along a face `a : R ⟶ P`, the comparison of `pulledBackMarking` is given by the
composition isomorphisms and one 2-cell. -/
theorem pulledBackMarking_face (lam : Cell(P, X; p, q.vcomp π))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {K : DerivedCategory (DifferentialStackModules X)}
    (m : E ≅ (dmStackDerivedPullback π hX hZ).obj K) (a : StackInGroupoids.Hom R P) :
    (dmStackDerivedPullback a hP hR).map (pulledBackMarking q π p hX hZ hP lam m).hom ≫
        (dmDerivedPullbackCompIso p a hX hP hR).inv.app K =
      (dmStackDerivedPullback a hP hR).map ((dmStackDerivedPullback q hZ hP).map m.hom) ≫
        (dmDerivedPullbackCompIso q a hZ hP hR).inv.app ((dmStackDerivedPullback π hX hZ).obj K) ≫
        (dmDerivedPullbackCompIso π (a.vcomp q) hX hZ hR).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hR
          (Bicategory.associator (B := SchPseudofunctor.{u}) a q π ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a lam.symm)).hom.app K := by
  have hinv : (dmEtaleDerivedTwoMorphism hX hP lam).inv.app K =
      (dmEtaleDerivedTwoMorphism hX hP lam.symm).hom.app K :=
    dmEtaleDerivedTwoMorphism_inv_app hX hP lam K
  have h₁ := dmDerivedPullbackCompIso_whiskerLeft_app hX hP hR a lam.symm K
  have h₂ := dmDerivedPullbackCompIso_assoc_app hX hZ hP hR π q a K
  have h₃ := dmEtaleDerivedTwoMorphism_trans_app hX hR
    (Bicategory.associator (B := SchPseudofunctor.{u}) a q π)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a lam.symm) K
  rw [h₃]
  simp only [pulledBackMarking, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
    Functor.map_comp, Category.assoc]
  rw [hinv]
  refine congrArg (fun z => (dmStackDerivedPullback a hP hR).map
    ((dmStackDerivedPullback q hZ hP).map m.hom) ≫ z) ?_
  exact face_formal ((dmDerivedPullbackCompIso q a hZ hP hR).app _)
    ((dmDerivedPullbackCompIso π (a.vcomp q) hX hZ hR).app K)
    ((dmDerivedPullbackCompIso (q.vcomp π) a hX hP hR).app K)
    ((dmStackDerivedPullback a hP hR).mapIso ((dmDerivedPullbackCompIso π q hX hZ hP).app K))
    ((dmDerivedPullbackCompIso p a hX hP hR).app K) h₁ h₂

/-- The two face comparisons of an object pulled back from `X` differ by the 2-cell between the
two composites `R ⟶ Z`. -/
theorem pulledBackMarking_overlap (lam : Cell(P, X; p, q.vcomp π))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {K : DerivedCategory (DifferentialStackModules X)}
    (m : E ≅ (dmStackDerivedPullback π hX hZ).obj K) (a b : StackInGroupoids.Hom R P)
    (c : Cell(R, Z; a.vcomp q, b.vcomp q)) :
    (dmStackDerivedPullback a hP hR).map (pulledBackMarking q π p hX hZ hP lam m).hom ≫
        (dmDerivedPullbackCompIso p a hX hP hR).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hX hR
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a lam ≪≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) a q π).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c π ≪≫
            Bicategory.associator (B := SchPseudofunctor.{u}) b q π ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b lam.symm)).hom.app K =
      (dmDerivedPullbackSquareOfTwoCell q a q b c hZ hP hP hR).hom.app E ≫
        (dmStackDerivedPullback b hP hR).map (pulledBackMarking q π p hX hZ hP lam m).hom ≫
        (dmDerivedPullbackCompIso p b hX hP hR).inv.app K := by
  have ha := pulledBackMarking_face q π p hX hZ hP hR lam m a
  have hb := pulledBackMarking_face q π p hX hZ hP hR lam m b
  have hw := dmDerivedPullbackCompIso_whiskerRight_app hX hZ hR π c K
  have hn : (dmDerivedPullbackSquareOfTwoCell q a q b c hZ hP hP hR).hom.app E ≫
        (dmStackDerivedPullback b hP hR).map ((dmStackDerivedPullback q hZ hP).map m.hom) =
      (dmStackDerivedPullback a hP hR).map ((dmStackDerivedPullback q hZ hP).map m.hom) ≫
        (dmDerivedPullbackSquareOfTwoCell q a q b c hZ hP hP hR).hom.app _ :=
    ((dmDerivedPullbackSquareOfTwoCell q a q b c hZ hP hP hR).hom.naturality m.hom).symm
  have ht : (dmEtaleDerivedTwoMorphism hX hR
        (Bicategory.associator (B := SchPseudofunctor.{u}) a q π ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a lam.symm)).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hX hR
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a lam ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) a q π).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c π ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) b q π ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b lam.symm)).hom.app K =
      (dmEtaleDerivedTwoMorphism hX hR
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c π)).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hX hR
          (Bicategory.associator (B := SchPseudofunctor.{u}) b q π ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b lam.symm)).hom.app K := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, ← dmEtaleDerivedTwoMorphism_trans_app]
    refine congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hR z).hom.app K) ?_
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ha, hb]
  simp only [Category.assoc]
  rw [ht]
  rw [reassoc_of% hn]
  refine congrArg (fun z => (dmStackDerivedPullback a hP hR).map
    ((dmStackDerivedPullback q hZ hP).map m.hom) ≫ z) ?_
  exact overlap_formal ((dmDerivedPullbackCompIso q a hZ hP hR).app _)
    ((dmDerivedPullbackCompIso π (a.vcomp q) hX hZ hR).app K)
    ((dmDerivedPullbackCompIso q b hZ hP hR).app _)
    ((dmDerivedPullbackCompIso π (b.vcomp q) hX hZ hR).app K) hw

end Face

end HodgeAtoms
