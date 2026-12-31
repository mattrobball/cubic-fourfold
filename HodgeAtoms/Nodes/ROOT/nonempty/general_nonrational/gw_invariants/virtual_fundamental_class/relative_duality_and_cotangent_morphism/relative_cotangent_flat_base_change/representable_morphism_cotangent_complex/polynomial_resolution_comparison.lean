module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Augmented
public import StacksFrontier.Cotangent.StandardResolution
import StacksFrontier.Cotangent.SheavesOfRings.InverseImageStandardResolution

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u u' v'

/-- The TauCeti and StacksFrontier polynomial comonads on commutative `A`-algebras
in a single universe are equal: both are the comonad of the free-forgetful
adjunction, with the same counit (polynomial evaluation) and comultiplication
(variable insertion). -/
theorem polynomialComonadTauCeti_eq (A : Type u) [CommRing A] :
    _root_.CommAlgCat.polynomialComonad.{u, u} A =
      Stacks.CommAlgCat.polynomialComonad.{u, u} A := by
  have hF : (_root_.CommAlgCat.polynomialComonad.{u, u} A).toFunctor =
      (Stacks.CommAlgCat.polynomialComonad.{u, u} A).toFunctor := rfl
  have hε : (_root_.CommAlgCat.polynomialComonad.{u, u} A).ε =
      (Stacks.CommAlgCat.polynomialComonad.{u, u} A).ε := by
    ext B x
    rw [CommAlgCat.polynomialComonad_ε_app_hom]
    exact (DFunLike.congr_fun (Stacks.CommAlgCat.polynomialComonad_counit A B) x).symm
  have hδ : (_root_.CommAlgCat.polynomialComonad.{u, u} A).δ =
      (Stacks.CommAlgCat.polynomialComonad.{u, u} A).δ := by
    ext B x
    rw [CommAlgCat.polynomialComonad_δ_app_hom]
    exact (DFunLike.congr_fun (Stacks.CommAlgCat.polynomialComonad_comul A B) x).symm
  cases hT : _root_.CommAlgCat.polynomialComonad.{u, u} A with
  | mk F₁ ε₁ δ₁ co₁ lc₁ rc₁ =>
  cases hS : Stacks.CommAlgCat.polynomialComonad.{u, u} A with
  | mk F₂ ε₂ δ₂ co₂ lc₂ rc₂ =>
  simp only [Comonad.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg Comonad.toFunctor hT).symm.trans
      (hF.trans (congrArg Comonad.toFunctor hS))
  · have e1 : ε₁ ≍ (_root_.CommAlgCat.polynomialComonad.{u, u} A).ε := by rw [hT]
    have e3 : (Stacks.CommAlgCat.polynomialComonad.{u, u} A).ε ≍ ε₂ := by rw [hS]
    exact e1.trans ((heq_of_eq hε).trans e3)
  · have e1 : δ₁ ≍ (_root_.CommAlgCat.polynomialComonad.{u, u} A).δ := by rw [hT]
    have e3 : (Stacks.CommAlgCat.polynomialComonad.{u, u} A).δ ≍ δ₂ := by rw [hS]
    exact e1.trans ((heq_of_eq hδ).trans e3)

/-- The faces and degeneracies of TauCeti's simplicial resolution of a comonad are
Godement's faces and degeneracies, once the iterated stages are identified with the
iterates of the underlying endofunctor. The comonad is given twice, with an equality,
so that two presentations of one comonad can be compared without transport. -/
theorem resolutionFaceDegeneracy_eq_godement {C : Type u'} [Category.{v'} C]
    {G G' : Comonad C} (h : G = G')
    (hs : ∀ n, G.resolutionStage n = (Stacks.CategoryTheory.Functor.iterate (G' : C ⥤ C)) n) :
    (∀ (n : ℕ) (j : Fin (n + 1)), G.resolutionFace n j =
      eqToHom (hs (n + 1)) ≫ Stacks.CategoryTheory.Godement.face G'.ε n j ≫ eqToHom (hs n).symm) ∧
    (∀ (n : ℕ) (j : Fin (n + 1)), G.resolutionDegeneracy n j =
      eqToHom (hs (n + 1)) ≫ Stacks.CategoryTheory.Godement.degeneracy G'.δ n j ≫ eqToHom (hs (n + 2)).symm) := by
  subst h
  -- The counit and comultiplication commute with transport along an object equality.
  have hε : ∀ {X X' : C} (p : X = X') (p' : G.obj X = G.obj X'),
      G.ε.app X = eqToHom p' ≫ G.ε.app X' ≫ eqToHom p.symm := by
    intro X X' p p'
    subst p
    simp
  have hδ : ∀ {X X' : C} (p' : G.obj X = G.obj X') (p'' : G.obj (G.obj X) = G.obj (G.obj X')),
      X = X' → G.δ.app X = eqToHom p' ≫ G.δ.app X' ≫ eqToHom p''.symm := by
    intro X X' p' p'' p
    subst p
    simp
  -- Applying the comonad to a transported map transports its image.
  have hmap : ∀ {X X' Y Y' : C} (p : X = X') (q : Y = Y') (f : X ⟶ Y) (f' : X' ⟶ Y')
      (p' : G.obj X = G.obj X') (q' : G.obj Y = G.obj Y'),
      f = eqToHom p ≫ f' ≫ eqToHom q.symm →
        G.map f = eqToHom p' ≫ G.map f' ≫ eqToHom q'.symm := by
    intro X X' Y Y' p q f f' p' q' hf
    subst p q hf
    simp
  have hobj : ∀ (n : ℕ) (X : C), (G.resolutionStage n).obj X = ((Stacks.CategoryTheory.Functor.iterate (G : C ⥤ C)) n).obj X :=
    fun n X => congrArg (fun F : C ⥤ C => F.obj X) (hs n)
  refine ⟨fun n => ?_, fun n => ?_⟩
  · induction n with
    | zero =>
      intro j
      ext X
      rw [Fin.eq_zero j, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
        Comonad.resolutionFace_zero_app, Stacks.CategoryTheory.Godement.Prep.face_zero, Functor.whiskerLeft_app]
      exact hε (hobj 0 X) (hobj 1 X)
    | succ n ih =>
      intro j
      ext X
      rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
      induction j using Fin.cases with
      | zero =>
        rw [Comonad.resolutionFace_zero_app, Stacks.CategoryTheory.Godement.Prep.face_zero, Functor.whiskerLeft_app]
        exact hε (hobj (n + 1) X) (hobj (n + 2) X)
      | succ i =>
        rw [Comonad.resolutionFace_succ_app, Stacks.CategoryTheory.Godement.Prep.face_succ, Functor.whiskerRight_app]
        have hi := congrArg (fun α => NatTrans.app α X) (ih i)
        simp only [NatTrans.comp_app, eqToHom_app] at hi
        exact hmap (hobj (n + 1) X) (hobj n X) _ _ (hobj (n + 2) X) (hobj (n + 1) X) hi
  · induction n with
    | zero =>
      intro j
      ext X
      rw [Fin.eq_zero j, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
        Comonad.resolutionDegeneracy_zero_app, Stacks.CategoryTheory.Godement.Prep.degeneracy_zero,
        Functor.whiskerLeft_app]
      exact hδ (hobj 1 X) (hobj 2 X) (hobj 0 X)
    | succ n ih =>
      intro j
      ext X
      rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
      induction j using Fin.cases with
      | zero =>
        rw [Comonad.resolutionDegeneracy_zero_app, Stacks.CategoryTheory.Godement.Prep.degeneracy_zero,
          Functor.whiskerLeft_app]
        exact hδ (hobj (n + 2) X) (hobj (n + 3) X) (hobj (n + 1) X)
      | succ i =>
        rw [Comonad.resolutionDegeneracy_succ_app, Stacks.CategoryTheory.Godement.Prep.degeneracy_succ,
          Functor.whiskerRight_app]
        have hi := congrArg (fun α => NatTrans.app α X) (ih i)
        simp only [NatTrans.comp_app, eqToHom_app] at hi
        exact hmap (hobj (n + 1) X) (hobj (n + 2) X) _ _ (hobj (n + 2) X) (hobj (n + 3) X) hi

/-- TauCeti's augmented polynomial resolution and the StacksFrontier standard resolution of
commutative `A`-algebras are naturally isomorphic as augmented simplicial algebras, by an
isomorphism that is the identity on the augmentation point. -/
theorem exists_polynomialAugmentedResolutionIsoStandard (A : Type u) [CommRing A] :
    ∃ e : CommAlgCat.polynomialAugmentedResolution.{u, u} A ≅
        Stacks.CommAlgCat.standardResolutionFunctor.{u, u} A,
      ∀ B : CommAlgCat.{u} A, (e.hom.app B).right = 𝟙 B := by
  have hG := polynomialComonadTauCeti_eq A
  -- The stages of TauCeti's resolution are the iterates of the StacksFrontier comonad.
  have hs : ∀ n, (_root_.CommAlgCat.polynomialComonad.{u, u} A).resolutionStage n =
      (Stacks.CategoryTheory.Functor.iterate (Stacks.CommAlgCat.polynomialComonad.{u, u} A : CommAlgCat.{u} A ⥤ CommAlgCat.{u} A)) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (· ⋙ (_root_.CommAlgCat.polynomialComonad.{u, u} A).toFunctor) ih).trans
        (congrArg (fun G : Comonad (CommAlgCat.{u} A) =>
          (Stacks.CategoryTheory.Functor.iterate (Stacks.CommAlgCat.polynomialComonad.{u, u} A).toFunctor) n ⋙ G.toFunctor) hG)
  have hFD := resolutionFaceDegeneracy_eq_godement hG hs
  have K : ∀ n : ℕ, (_root_.CommAlgCat.polynomialComonad.{u, u} A).resolutionStage (n + 1) =
      (Stacks.CommAlgCat.standardEndofunctor.{u, u} A).left.obj (Opposite.op (SimplexCategory.mk n)) :=
    fun n => (hs (n + 1)).trans (Stacks.CommAlgCat.standardEndofunctor_obj A n).symm
  -- The levelwise identifications commute with faces and degeneracies, first as
  -- transformations of endofunctors, then at each algebra.
  have hδF : ∀ (n : ℕ) (j : Fin (n + 2)),
      (_root_.CommAlgCat.polynomialComonad.{u, u} A).resolutionFace (n + 1) j ≫ eqToHom (K n) =
        eqToHom (K (n + 1)) ≫ (Stacks.CommAlgCat.standardEndofunctor.{u, u} A).left.δ j := by
    intro n j
    rw [hFD.1 (n + 1) j, Stacks.CommAlgCat.standardEndofunctor_face]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hσF : ∀ (n : ℕ) (j : Fin (n + 1)),
      (_root_.CommAlgCat.polynomialComonad.{u, u} A).resolutionDegeneracy n j ≫
          eqToHom (K (n + 1)) =
        eqToHom (K n) ≫ (Stacks.CommAlgCat.standardEndofunctor.{u, u} A).left.σ j := by
    intro n j
    rw [hFD.2 n j, Stacks.CommAlgCat.standardEndofunctor_degeneracy]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hδ : ∀ (B : CommAlgCat.{u} A) (n : ℕ) (j : Fin (n + 2)),
      ((_root_.CommAlgCat.polynomialComonad.{u, u} A).simplicialResolution.obj B).δ j ≫
          ((eqToIso (K n)).app B).hom =
        ((eqToIso (K (n + 1))).app B).hom ≫ (Stacks.CommAlgCat.standardResolution A B).left.δ j := by
    intro B n j
    rw [Comonad.simplicialResolution_δ]
    exact congr_app (hδF n j) B
  have hσ : ∀ (B : CommAlgCat.{u} A) (n : ℕ) (j : Fin (n + 1)),
      ((_root_.CommAlgCat.polynomialComonad.{u, u} A).simplicialResolution.obj B).σ j ≫
          ((eqToIso (K (n + 1))).app B).hom =
        ((eqToIso (K n)).app B).hom ≫ (Stacks.CommAlgCat.standardResolution A B).left.σ j := by
    intro B n j
    rw [Comonad.simplicialResolution_σ]
    exact congr_app (hσF n j) B
  let L : ∀ B : CommAlgCat.{u} A,
      (_root_.CommAlgCat.polynomialComonad.{u, u} A).simplicialResolution.obj B ≅
        (Stacks.CommAlgCat.standardResolution A B).left := fun B =>
    Stacks.CategoryTheory.SimplicialObject.isoOfFacesAndDegeneracies (fun n => (eqToIso (K n)).app B) (hδ B) (hσ B)
  -- The two counits agree after transport along an equality of functors.
  have hε : ∀ {G G' : Comonad (CommAlgCat.{u} A)} (_ : G = G') {F : CommAlgCat.{u} A ⥤ CommAlgCat.{u} A}
      (p : 𝟭 _ = F) (q : (G : CommAlgCat.{u} A ⥤ CommAlgCat.{u} A) = F ⋙ (G' : _ ⥤ _)) (r : F = 𝟭 _),
      G.ε = eqToHom q ≫ Functor.whiskerLeft F G'.ε ≫ eqToHom r := by
    intro G G' h F p q r
    subst h p
    ext X
    simp
  -- The augmentations agree in degree zero.
  have h0F : eqToHom (K 0) ≫ (Stacks.CommAlgCat.standardEndofunctor.{u, u} A).hom.app
        (Opposite.op (SimplexCategory.mk 0)) ≫
        eqToHom (Stacks.CommAlgCat.standardEndofunctor_right.{u, u} A) =
      (_root_.CommAlgCat.polynomialComonad.{u, u} A).ε := by
    rw [Stacks.CommAlgCat.standardEndofunctor_augmentation, Stacks.CategoryTheory.Godement.Prep.face_zero,
      hε hG (hs 0) (congrArg (fun G : Comonad (CommAlgCat.{u} A) =>
        (G : CommAlgCat.{u} A ⥤ CommAlgCat.{u} A)) hG) (hs 0).symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have hc : ∀ {P Q R : CommAlgCat.{u} A ⥤ CommAlgCat.{u} A} (W : Q ⟶ R) (a b : P = Q)
        (c : R = R), eqToHom a ≫ W = eqToHom b ≫ W ≫ eqToHom c := by
      intros
      simp
    exact hc _ _ _ _
  have h0 : ∀ B : CommAlgCat.{u} A,
      (L B).hom.app (Opposite.op (SimplexCategory.mk 0)) ≫
          (Stacks.CommAlgCat.standardResolution A B).hom.app (Opposite.op (SimplexCategory.mk 0)) =
        ((_root_.CommAlgCat.polynomialComonad.{u, u} A).simplicialResolutionAugmentation B).app
          (Opposite.op (SimplexCategory.mk 0)) ≫ 𝟙 B := by
    intro B
    have h := congr_app h0F B
    simp only [NatTrans.comp_app, eqToHom_app] at h
    have hc : ∀ {P Q R S : CommAlgCat.{u} A} (M : Q ⟶ R) (k k' : P = Q) (r r' : R = S),
        eqToHom k ≫ ((M ≫ 𝟙 R) ≫ eqToHom r) = (eqToHom k' ≫ M ≫ eqToHom r') ≫ 𝟙 S := by
      intros
      simp
    rw [Comonad.simplicialResolutionAugmentation_app_zero]
    change (eqToHom (K 0)).app B ≫
        ((((Stacks.CommAlgCat.standardEndofunctor.{u, u} A).hom.app
          (Opposite.op (SimplexCategory.mk 0))).app B ≫ 𝟙 _) ≫
          eqToHom (congrArg (fun F : CommAlgCat.{u} A ⥤ CommAlgCat.{u} A => F.obj B)
            (Stacks.CommAlgCat.standardEndofunctor_right.{u, u} A))) = _
    rw [eqToHom_app, ← h]
    exact hc _ _ _ _ _
  have w : ∀ B : CommAlgCat.{u} A,
      (𝟭 _).map (L B).hom ≫ (Stacks.CommAlgCat.standardResolution A B).hom =
        ((CommAlgCat.polynomialAugmentedResolution.{u, u} A).obj B).hom ≫
          (SimplicialObject.const _).map (Iso.refl B).hom := by
    intro B
    refine NatTrans.ext (funext fun n => ?_)
    obtain ⟨⟨k⟩⟩ := n
    exact Stacks.CategoryTheory.SimplicialObject.hom_comp_toConst_of_zero
      ((_root_.CommAlgCat.polynomialComonad.{u, u} A).simplicialResolutionAugmentation B)
      (Stacks.CommAlgCat.standardResolution A B).hom (L B) (𝟙 B) (h0 B) k
  refine ⟨NatIso.ofComponents (fun B => Comma.isoMk (L B) (Iso.refl B) (w B)) ?_,
    fun B => rfl⟩
  intro B B' f
  apply Comma.hom_ext
  · refine NatTrans.ext (funext fun n => ?_)
    obtain ⟨⟨k⟩⟩ := n
    change ((_root_.CommAlgCat.polynomialComonad.{u, u} A).resolutionStage (k + 1)).map f ≫
        (eqToHom (K k)).app B' =
      (eqToHom (K k)).app B ≫
        ((Stacks.CommAlgCat.standardEndofunctor.{u, u} A).left.obj
          (Opposite.op (SimplexCategory.mk k))).map f
    exact (eqToHom (K k)).naturality f
  · change f ≫ 𝟙 B' = 𝟙 B ≫ f
    simp

end HodgeAtoms.Stack
