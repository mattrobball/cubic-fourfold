module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# The pseudofunctor of genus-zero marked maps on the slice over a base scheme
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

variable {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)

/-- Restriction of genus-zero marked maps along `a : T ⟶ T'` over `S`: Tau Ceti's base change of
prestable maps along `a`, followed by the target change `(Y ×_S T') ×_{T'} T ⟶ Y ×_S T`, which is
the induced pullback morphism `pullback.map`. -/
def markedMapPull {T T' : Over S} (a : T ⟶ T') :
    MarkedMapObject sY T'.hom n ⥤ MarkedMapObject sY T.hom n :=
  Functor.core (ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ PrestableMap.pullbackFunctor a.left ⋙
      PrestableMap.postcompFunctor
        (pullback.map (pullback.snd sY T'.hom) a.left sY T.hom
          (pullback.fst sY T'.hom) (𝟙 _) T'.hom (by simp [pullback.condition]) (by simp))
        (by simp))
    (fun F => GenusZero.of_isPullback (IsPullback.of_hasPullback F.obj.curve.toBase a.left)
      F.property))

/-- Restriction along the identity is isomorphic to the identity: on curves, the first
projection `C ×_T T ⟶ C`. -/
def markedMapPullId (T : Over S) : markedMapPull sY n (𝟙 T) ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X => Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
      (F := (X.of.obj.pullback (𝟙 T.left)).postcomp
        (pullback.map (pullback.snd sY T.hom) (𝟙 T.left) sY T.hom
          (pullback.fst sY T.hom) (𝟙 _) T.hom (by simp [pullback.condition]) (by simp))
        (by simp))
      (G := X.of.obj) X.of.obj.curve.pullbackIdIso (by
        dsimp only [PrestableMap.postcomp, PrestableMap.pullback, PointedPrestableFamily.pullback]
        ext <;> simp [pullback.condition]))))
    (by
      intro X X' f
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply PrestableMap.hom_ext
      apply PointedPrestableFamily.hom_ext
      simp only [markedMapPull, CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
        Core.isoMk_hom_iso, ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        PointedPrestableFamily.comp_hom, Functor.id_map]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve, PrestableMap.isoMk_hom_curve]
      simp only [Functor.comp_map, PrestableMap.pullbackFunctor_map, Core.inclusion_map,
        ObjectProperty.ι_map]
      erw [PrestableMap.postcompFunctor_map_curve, PrestableMap.pullbackMap_curve]
      exact congrArg PointedPrestableFamily.Hom.hom
        (PointedPrestableFamily.pullbackIdIso_hom_naturality f.iso.hom.hom.curve))

/-- Restriction along a composite is isomorphic to the composite of the restrictions: on curves,
the canonical isomorphism `C ×_{T} T'' ≅ (C ×_T T') ×_{T'} T''`. -/
def markedMapPullComp {T T' T'' : Over S} (a : T' ⟶ T) (b : T'' ⟶ T') :
    markedMapPull sY n (b ≫ a) ≅ markedMapPull sY n a ⋙ markedMapPull sY n b :=
  NatIso.ofComponents
    (fun X => Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
      (F := (X.of.obj.pullback (b.left ≫ a.left)).postcomp
          (pullback.map (pullback.snd sY T.hom) (b ≫ a).left sY T''.hom
            (pullback.fst sY T.hom) (𝟙 T''.left) T.hom (by simp [pullback.condition]) (by simp) :
            pullback (pullback.snd sY T.hom) (b ≫ a).left ⟶ pullback sY T''.hom)
          (by simp))
      (G := (((X.of.obj.pullback a.left).postcomp
          (pullback.map (pullback.snd sY T.hom) a.left sY T'.hom
            (pullback.fst sY T.hom) (𝟙 T'.left) T.hom (by simp [pullback.condition]) (by simp) :
            pullback (pullback.snd sY T.hom) a.left ⟶ pullback sY T'.hom)
          (by simp)).pullback
          b.left).postcomp
        (pullback.map (pullback.snd sY T'.hom) b.left sY T''.hom
          (pullback.fst sY T'.hom) (𝟙 T''.left) T'.hom (by simp [pullback.condition]) (by simp) :
          pullback (pullback.snd sY T'.hom) b.left ⟶ pullback sY T''.hom)
        (by simp))
      (X.of.obj.curve.pullbackCompIso a.left b.left).symm (by
        rw [Iso.symm_hom, PointedPrestableFamily.pullbackCompIso_inv_hom]
        dsimp only [PrestableMap.postcomp, PrestableMap.pullback, PointedPrestableFamily.pullback]
        ext <;> simp))))
    (by
      intro X X' f
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply PrestableMap.hom_ext
      simp only [markedMapPull, CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
        Core.isoMk_hom_iso, ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
        Functor.comp_map]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve, PrestableMap.isoMk_hom_curve]
      simp only [Functor.comp_map, PrestableMap.pullbackFunctor_map, Core.inclusion_map,
        ObjectProperty.ι_map, Iso.symm_hom, Functor.core_map_iso_hom, ObjectProperty.lift_map,
        ObjectProperty.homMk_hom]
      dsimp only [PrestableMap.postcompFunctor]
      simp only [PrestableMap.pullbackMap_curve]
      exact PointedPrestableFamily.pullbackCompIso_inv_naturality a.left b.left f.iso.hom.hom.curve)

/-- The pseudofunctor of genus-zero marked maps on `Sch/S`. -/
@[blueprint "def.stack_layer.marked_map_slice_pseudofunctor"]
def markedMapSlicePseudofunctor : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} := by
  have hc : ∀ {A B C : Over S} (a : B ⟶ A) (b : C ⟶ B) (X : MarkedMapObject sY A.hom n),
      ((markedMapPullComp sY n a b).hom.app X).iso.hom.hom.curve.hom =
        (pullbackLeftPullbackSndIso X.of.obj.curve.toBase a.left b.left).inv := by
    intro A B C a b X
    simp only [markedMapPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    simp
    rfl
  have hc' : ∀ {A B C : Over S} (a : B ⟶ A) (b : C ⟶ B) (X : MarkedMapObject sY A.hom n),
      ((markedMapPullComp sY n a b).inv.app X).iso.hom.hom.curve.hom =
        (pullbackLeftPullbackSndIso X.of.obj.curve.toBase a.left b.left).hom := by
    intro A B C a b X
    simp only [markedMapPullComp, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso, Iso.symm_hom]
    erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve]
    simp
    rfl
  have hi : ∀ {A : Over S} (X : MarkedMapObject sY A.hom n),
      ((markedMapPullId sY n A).hom.app X).iso.hom.hom.curve.hom =
        pullback.fst X.of.obj.curve.toBase (𝟙 A.left) := by
    intro A X
    simp only [markedMapPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    simp
    rfl
  have hm : ∀ {A B : Over S} (a : B ⟶ A) {X X' : MarkedMapObject sY A.hom n} (φ : X ⟶ X'),
      ((markedMapPull sY n a).map φ).iso.hom.hom.curve.hom =
        pullback.map _ _ _ _ φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    intro A B a X X' φ
    simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
      ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
      PrestableMap.pullbackFunctor_map]
    dsimp only [PrestableMap.postcompFunctor]
    simp only [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
    rfl
  have hE : ∀ {A B : Over S} (k₁ k₂ : B ⟶ A) (e : k₁ = k₂) (X : MarkedMapObject sY A.hom n)
      (h' : (markedMapPull sY n k₁).obj X = (markedMapPull sY n k₂).obj X),
      (eqToHom h').iso.hom.hom.curve.hom = pullback.map X.of.obj.curve.toBase k₁.left
        X.of.obj.curve.toBase k₂.left (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by rw [e]; simp) := by
    intro A B k₁ k₂ e X h'
    subst e
    simp only [eqToHom_refl]
    refine (pullback.hom_ext ?_ ?_).symm <;> simp <;> rfl
  have assoc : ∀ {b₀ b₁ b₂ b₃ : (Over S)ᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (X : MarkedMapObject sY b₀.unop.hom n) (e : _),
      ((markedMapPullComp sY n (f ≫ g).unop h.unop).hom.app X ≫
        (markedMapPull sY n h.unop).map ((markedMapPullComp sY n f.unop g.unop).hom.app X) ≫
          (markedMapPullComp sY n g.unop h.unop).inv.app ((markedMapPull sY n f.unop).obj X) ≫
            (markedMapPullComp sY n f.unop (g ≫ h).unop).inv.app X) = eqToHom e := by
    intro b₀ b₁ b₂ b₃ f g h X e
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom, hc, hc', hm]
    have hk : h.unop ≫ (f ≫ g).unop = (g ≫ h).unop ≫ f.unop := by simp
    rw [hE _ _ hk X e]
    have key : ∀ {C A₀ A₁ A₂ A₃ : Scheme.{u}} (p : C ⟶ A₀) (k₁ : A₁ ⟶ A₀) (k₂ : A₂ ⟶ A₁)
        (k₃ : A₃ ⟶ A₂),
        (pullbackLeftPullbackSndIso p (k₂ ≫ k₁) k₃).inv ≫
          pullback.map (pullback.snd p (k₂ ≫ k₁)) k₃ (pullback.snd (pullback.snd p k₁) k₂) k₃
            (pullbackLeftPullbackSndIso p k₁ k₂).inv (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          (pullbackLeftPullbackSndIso (pullback.snd p k₁) k₂ k₃).hom ≫
            (pullbackLeftPullbackSndIso p k₁ (k₃ ≫ k₂)).hom =
          pullback.map p (k₃ ≫ k₂ ≫ k₁) p ((k₃ ≫ k₂) ≫ k₁) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
            (by simp) := by
      intro C A₀ A₁ A₂ A₃ p k₁ k₂ k₃
      ext <;> simp
    exact key _ _ _ _
  have leftU : ∀ {b₀ b₁ : (Over S)ᵒᵖ} (f : b₀ ⟶ b₁) (X : MarkedMapObject sY b₀.unop.hom n)
      (e : _),
      ((markedMapPullComp sY n (𝟙 b₀).unop f.unop).hom.app X ≫
        (markedMapPull sY n f.unop).map ((markedMapPullId sY n b₀.unop).hom.app X)) =
        eqToHom e := by
    intro b₀ b₁ f X e
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom, hc, hm, hi]
    have hk : f.unop ≫ (𝟙 b₀).unop = f.unop := by simp
    rw [hE _ _ hk X e]
    have key : ∀ {C A₀ A₁ : Scheme.{u}} (p : C ⟶ A₀) (k : A₁ ⟶ A₀),
        (pullbackLeftPullbackSndIso p (𝟙 A₀) k).inv ≫
          pullback.map (pullback.snd p (𝟙 A₀)) k p k (pullback.fst p (𝟙 A₀)) (𝟙 _) (𝟙 _)
            (by simp [pullback.condition]) (by simp) =
          pullback.map p (k ≫ 𝟙 A₀) p k (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      intro C A₀ A₁ p k
      ext <;> simp
    exact key _ _
  have rightU : ∀ {b₀ b₁ : (Over S)ᵒᵖ} (f : b₀ ⟶ b₁) (X : MarkedMapObject sY b₀.unop.hom n)
      (e : _),
      ((markedMapPullComp sY n f.unop (𝟙 b₁).unop).hom.app X ≫
        (markedMapPullId sY n b₁.unop).hom.app ((markedMapPull sY n f.unop).obj X)) =
        eqToHom e := by
    intro b₀ b₁ f X e
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom, hc, hi]
    have hk : (𝟙 b₁).unop ≫ f.unop = f.unop := by simp
    rw [hE _ _ hk X e]
    have key : ∀ {C A₀ A₁ : Scheme.{u}} (p : C ⟶ A₀) (k : A₁ ⟶ A₀),
        (pullbackLeftPullbackSndIso p k (𝟙 A₁)).inv ≫ pullback.fst (pullback.snd p k) (𝟙 A₁) =
          pullback.map p (𝟙 A₁ ≫ k) p k (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      intro C A₀ A₁ p k
      ext <;> simp [pullback.condition]
    exact key _ _
  exact LocallyDiscrete.mkPseudofunctor
    (fun T => Cat.of (MarkedMapObject sY T.unop.hom n))
    (fun a => (markedMapPull sY n a.unop).toCatHom)
    (fun T => Cat.Hom.isoMk (markedMapPullId sY n T.unop))
    (fun f g => Cat.Hom.isoMk (markedMapPullComp sY n f.unop g.unop))
    (by
      intro _ _ _ _ f g h
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.associator_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, eqToHom_refl,
        Category.id_comp]
      exact assoc f g h X _)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.leftUnitor_hom_app, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      exact leftU f X _)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app,
        Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      exact rightU f X _)

end HodgeAtoms.Stack
