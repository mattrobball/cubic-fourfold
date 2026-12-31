module

public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Fibrewise equivalences of 2-fibre products over a fixed factor

For `Cat`-valued pseudofunctors on schemes, we record when a comparison between two 2-fibre
products sharing the first factor `A` is a fibrewise equivalence compatible with the first
projections: changing the second leg along a fibrewise equivalence, changing the first leg by
an invertible 2-cell, and the pasting law. These relations compose and invert.
-/

public section

open CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section TwoFiberOverEquiv

/-- Fibrewise equivalences compatible with maps to a fixed `Y` compose. -/
theorem overEquiv_trans {P Q R Y : SchPseudofunctor.{u}} {p : P ⟶ Y} {q : Q ⟶ Y}
    {r : R ⟶ Y}
    (hPQ : ∃ F : P ⟶ Q, (∀ X, (F.app X).toFunctor.IsEquivalence) ∧ Nonempty (F ≫ q ≅ p))
    (hQR : ∃ G : Q ⟶ R, (∀ X, (G.app X).toFunctor.IsEquivalence) ∧ Nonempty (G ≫ r ≅ q)) :
    ∃ H : P ⟶ R, (∀ X, (H.app X).toFunctor.IsEquivalence) ∧ Nonempty (H ≫ r ≅ p) := by
  obtain ⟨F, hF, ⟨cF⟩⟩ := hPQ
  obtain ⟨G, hG, ⟨cG⟩⟩ := hQR
  refine ⟨F ≫ G, fun X => ?_, ⟨α_ F G r ≪≫ whiskerLeftIso F cG ≪≫ cF⟩⟩
  have := hF X
  have := hG X
  exact Functor.isEquivalence_trans (F.app X).toFunctor (G.app X).toFunctor

/-- A fibrewise equivalence compatible with maps to a fixed `Y` has a quasi-inverse with the
same property. -/
theorem overEquiv_symm {P Q Y : SchPseudofunctor.{u}} {p : P ⟶ Y} {q : Q ⟶ Y}
    (hPQ : ∃ F : P ⟶ Q, (∀ X, (F.app X).toFunctor.IsEquivalence) ∧ Nonempty (F ≫ q ≅ p)) :
    ∃ G : Q ⟶ P, (∀ X, (G.app X).toFunctor.IsEquivalence) ∧ Nonempty (G ≫ p ≅ q) := by
  obtain ⟨F, hF, ⟨cF⟩⟩ := hPQ
  have := hF
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence F
  refine ⟨E.inv, fun X => ?_, ⟨whiskerLeftIso E.inv cF.symm ≪≫ (α_ E.inv F q).symm ≪≫
    whiskerRightIso E.counit q ≪≫ λ_ q⟩⟩
  have := hF X
  exact Functor.isEquivalence_inv (F.app X).toFunctor

/-- Pasting law: `A ×_M (M ×_D E) ≃ A ×_D E` over `A`. -/
theorem twoFiber_paste_overEquiv {A M D E : SchPseudofunctor.{u}} (f : A ⟶ M) (g : M ⟶ D)
    (h : E ⟶ D) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g h) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (f ≫ g) h,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f ≫ g) h ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g h)) :=
  ⟨TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst g h f,
    fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app g h f X,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompFst (f ≫ g) h _ _
      (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso g h f)⟩⟩

/-- Changing the first leg by an invertible 2-cell `φ : f ≅ f'` gives a fibrewise equivalence
`A ×_{f,D} E ≃ A ×_{f',D} E` compatible with both projections. -/
theorem twoFiber_leftIso_overEquiv {A D E : SchPseudofunctor.{u}} {f f' : A ⟶ D}
    (φ : f ≅ f') (h : E ⟶ D) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f h ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f' h,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' h ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' h ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) := by
  let cell : ∀ {g g' : A ⟶ D} (_ : g ≅ g'),
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g h ≫ g' ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g h ≫ h :=
    fun {g g'} ψ => whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g h) ψ.symm ≪≫
      TauCeti.Stack.twoFiberProduct.iso g h
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f' h _ _ (cell φ)
  let L' := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f h _ _ (cell φ.symm)
  refine ⟨L, fun X => ?_, ⟨TauCeti.Stack.twoFiberProduct.liftCompFst f' h _ _ (cell φ)⟩,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd f' h _ _ (cell φ)⟩⟩
  let N : (f.app X).toFunctor ≅ (f'.app X).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp φ X)
  have hL : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f h).obj X,
      ((cell φ).hom.as.app X).toNatTrans.app k = N.inv.app k.fst ≫ k.iso.hom := by
    intro k
    simp only [cell, N, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.Hom.toNatIso_inv,
          Pseudofunctor.StrongTrans.isoApp_inv]
    rfl
  have hL' : ∀ k : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f' h).obj X,
      ((cell φ.symm).hom.as.app X).toNatTrans.app k = N.hom.app k.fst ≫ k.iso.hom := by
    intro k
    simp only [cell, N, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.Hom.toNatIso_hom,
          Pseudofunctor.StrongTrans.isoApp_hom, Iso.symm_symm_eq]
    rfl
  let unitIso : 𝟭 _ ≅ (L.app X).toFunctor ⋙ (L'.app X).toFunctor :=
    NatIso.ofComponents
      (fun k => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (f.app X).toFunctor.map (𝟙 _) ≫
            ((cell φ.symm).hom.as.app X).toNatTrans.app ((L.app X).toFunctor.obj k) =
          k.iso.hom ≫ (h.app X).toFunctor.map (𝟙 _)
        rw [hL']
        change (f.app X).toFunctor.map (𝟙 _) ≫ N.hom.app k.fst ≫
            ((cell φ).hom.as.app X).toNatTrans.app k = _
        rw [hL]
        have e1 : N.hom.app k.fst ≫ N.inv.app k.fst ≫ k.iso.hom = k.iso.hom :=
          Iso.hom_inv_id_app_assoc N k.fst k.iso.hom
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          ((Category.id_comp _).trans e1)).trans ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))
      (fun _ => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  let counitIso : (L'.app X).toFunctor ⋙ (L.app X).toFunctor ≅ 𝟭 _ :=
    NatIso.ofComponents
      (fun k => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (f'.app X).toFunctor.map (𝟙 _) ≫ k.iso.hom =
          ((cell φ).hom.as.app X).toNatTrans.app ((L'.app X).toFunctor.obj k) ≫
            (h.app X).toFunctor.map (𝟙 _)
        rw [hL]
        change _ = (N.inv.app k.fst ≫ ((cell φ.symm).hom.as.app X).toNatTrans.app k) ≫ _
        rw [hL']
        have e2 : N.inv.app k.fst ≫ N.hom.app k.fst ≫ k.iso.hom = k.iso.hom :=
          Iso.inv_hom_id_app_assoc N k.fst k.iso.hom
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).trans ((e2.symm.trans (Category.comp_id _).symm).trans
            (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))
      (fun _ => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  exact (CategoryTheory.Equivalence.mk (L.app X).toFunctor (L'.app X).toFunctor unitIso
    counitIso).isEquivalence_functor

/-- Changing the second leg along a fibrewise equivalence `e` with `e ≫ h' ≅ h` gives a
fibrewise equivalence `A ×_D E ≃ A ×_D E'` over `A`. -/
theorem twoFiber_rightLeg_overEquiv {A D E E' : SchPseudofunctor.{u}} (f : A ⟶ D)
    (h : E ⟶ D) (h' : E' ⟶ D) (e : E ⟶ E') (c : e ≫ h' ≅ h)
    (he : ∀ X, (e.app X).toFunctor.IsEquivalence) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f h ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f h',
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h' ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) := by
  obtain ⟨L2, hL2, -, ⟨c2⟩⟩ := twoFiber_leftIso_overEquiv c.symm f
  have S1 : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f h ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} h f,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h f ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h) :=
    ⟨TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f h,
      fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} f h X,
      ⟨TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} f h⟩⟩
  have S2 : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} h f ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (e ≫ h') f,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (e ≫ h') f ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h f) :=
    ⟨L2, hL2, ⟨c2⟩⟩
  have S3 : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} e
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' f) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} (e ≫ h') f,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (e ≫ h') f ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' f) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h' f) :=
    ⟨TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} h' f e,
      fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u} h' f e X,
      ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (e ≫ h') f _ _
        (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso.{u + 1, u} h' f e)⟩⟩
  have S4 : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} e
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' f) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} h' f,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h' f ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' f) ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h' f) :=
    ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} e (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' f),
      fun X => by
        have := he X
        exact TauCeti.Stack.twoFiberProduct.isEquivalence_snd_app.{u + 1, u} e
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h' f) X,
      ⟨Iso.refl _⟩⟩
  have S5 : ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} h' f ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f h',
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f h' ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h' f) :=
    ⟨TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} h' f,
      fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} h' f X,
      ⟨TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} h' f⟩⟩
  exact overEquiv_trans S1 (overEquiv_trans S2 (overEquiv_trans (overEquiv_symm S3)
    (overEquiv_trans S4 S5)))

/-- Changing the second leg by an invertible 2-cell `h ≅ h'` gives a fibrewise equivalence
`A ×_D E ≃ A ×_D E` compatible with the second projections. -/
theorem twoFiber_rightIso_overEquiv {A D E : SchPseudofunctor.{u}} (f : A ⟶ D) {h h' : E ⟶ D}
    (φ : h ≅ h') :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f h ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f h',
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h' ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) := by
  obtain ⟨L, hL, ⟨cL⟩, -⟩ := twoFiber_leftIso_overEquiv φ f
  exact overEquiv_trans
    ⟨TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f h,
      fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} f h X,
      ⟨TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} f h⟩⟩
    (overEquiv_trans ⟨L, hL, ⟨cL⟩⟩
      ⟨TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} h' f,
        fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} h' f X,
        ⟨TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} h' f⟩⟩)

/-- Changing the first leg along a fibrewise equivalence `e` with `e ≫ f' ≅ f` gives a
fibrewise equivalence `A ×_D E ≃ A' ×_D E` compatible with the second projections. -/
theorem twoFiber_leftLeg_overEquiv {A A' D E : SchPseudofunctor.{u}} (f : A ⟶ D) (f' : A' ⟶ D)
    (h : E ⟶ D) (e : A ⟶ A') (c : e ≫ f' ≅ f)
    (he : ∀ X, (e.app X).toFunctor.IsEquivalence) :
    ∃ F : TauCeti.Stack.twoFiberProduct.{u + 1, u} f h ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f' h,
      (∀ X, (F.app X).toFunctor.IsEquivalence) ∧
      Nonempty (F ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' h ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f h) :=
  overEquiv_trans
    ⟨TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} f h,
      fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} f h X,
      ⟨TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} f h⟩⟩
    (overEquiv_trans (twoFiber_rightLeg_overEquiv h f f' e c he)
      ⟨TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} h f',
        fun X => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} h f' X,
        ⟨TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} h f'⟩⟩)

end TwoFiberOverEquiv

end HodgeAtoms.Stack
