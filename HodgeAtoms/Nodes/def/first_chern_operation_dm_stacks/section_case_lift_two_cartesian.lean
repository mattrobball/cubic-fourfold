module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

/-!
# The lift of a section into the 2-fibre product is 2-Cartesian

Let `X` and `Y` be stacks in groupoids and let `q : X → Y` be a morphism with a section
`s : Y → X` (the section retraction `q ∘ s = id` given by an equality of strong
transformations). Let `T` be a scheme, `a : h_T → Y` a morphism from the stack of `T`, and let
`X_T = X ×_Y h_T` be the `2`-fibre product, with projections `pr1` and `pr2`. The lift
`sigma : h_T → X_T` of the pair `(s ∘ a, 1_T)` is then `2`-Cartesian over `s`: the square

```
h_T --sigma--> X_T
 |               |
 a             pr1
 |               |
 v     s         v
 Y -----------> X
```

is `2`-Cartesian. The proof is fibrewise: over a scheme `b`, the comparison functor is
shown to be an equivalence. The components of its structure isomorphism are the section
retraction at the image point; fullness follows from naturality of the retraction and the
subsingleton fibres of `h_T`, and essential surjectivity computes the preimage explicitly.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The bicategory structure on `Cat`-valued pseudofunctors on schemes. -/
local instance liftSectionBicat :
    Bicategory.{u + 1, u + 1} (SchPseudofunctor.{u}) :=
  @CategoryTheory.Pseudofunctor.StrongTrans.instBicategory
    (LocallyDiscrete Scheme.{u}ᵒᵖ)
    (CategoryTheory.locallyDiscreteBicategory (Scheme.{u}ᵒᵖ) :
      Bicategory.{u, u} (LocallyDiscrete Scheme.{u}ᵒᵖ))
    Cat.{u, u + 1} CategoryTheory.Cat.bicategory

/-- The category structure on `Cat`-valued pseudofunctors on schemes, from the bicategory. -/
local instance liftSectionCatStruct :
    CategoryStruct.{u + 1} (SchPseudofunctor.{u}) :=
  liftSectionBicat.toCategoryStruct

/-- The category structure on strong transformations of stacks in groupoids, from the
bicategory. -/
local instance liftSectionCategory (F G : SchPseudofunctor.{u}) :
    Category.{u + 1, u + 1} (Pseudofunctor.StrongTrans F G) :=
  liftSectionBicat.homCategory F G

/-- The `2`-cell filling the lift of the section into the `2`-fibre product: the section
retraction `Gamma : s.vcomp q ≅ id` whiskered along `a`, normalized by the associator and the
unitors. -/
def sectionLiftCell {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (s : StackInGroupoids.Hom Y X)
    (Gamma : s.vcomp q ≅ Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) Y) :
    (a.vcomp s).vcomp q ≅ (Pseudofunctor.StrongTrans.id _).vcomp a :=
  (Bicategory.associator (B := SchPseudofunctor.{u}) a s q).trans
    ((Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a Gamma).trans
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) a).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) a).symm))

-- The structure isomorphism of the lifted point, unfolded along an arbitrary scheme `b`:
-- after unfolding the cell built from the retraction, it is exactly the retraction isomorphism
-- at the image of `k` under `a`.
set_option backward.isDefEq.respectTransparency false in
lemma sectionLift_iso_hom_eq {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (s : StackInGroupoids.Hom Y X)
    (Gamma : s.vcomp q ≅ Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) Y)
    (b : Scheme.{u}ᵒᵖ) (k : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
    (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u, u, u + 1} q a (a.vcomp s)
        (Pseudofunctor.StrongTrans.id _) (sectionLiftCell q s Gamma a) ⟨b⟩ k).hom =
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Gamma ⟨b⟩)).hom.app
        ((a.app ⟨b⟩).toFunctor.obj k) := by
  have hL : (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u, u, u + 1} q a (a.vcomp s)
        (Pseudofunctor.StrongTrans.id _) (sectionLiftCell q s Gamma a) ⟨b⟩ k).hom =
      ((sectionLiftCell q s Gamma a).hom.as.app ⟨b⟩).toNatTrans.app k := rfl
  refine Eq.trans hL ?_
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  erw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Iso.trans_hom,
    CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.NatTrans.comp_app]
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.NatTrans.comp_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.rightUnitor_hom_as_app,
    Pseudofunctor.StrongTrans.leftUnitor_inv_as_app,
    Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.whiskerLeft_app, Cat.associator_hom_toNatTrans,
    Cat.rightUnitor_hom_toNatTrans, Cat.leftUnitor_inv_toNatTrans,
    Functor.associator_hom_app, Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app]
  change 𝟙 (((Pseudofunctor.StrongTrans.vcomp s q).app ⟨b⟩).toFunctor.obj
        ((a.app ⟨b⟩).toFunctor.obj k)) ≫
      (Gamma.hom.as.app ⟨b⟩).toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj k) ≫
      𝟙 (((Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor).app ⟨b⟩).toFunctor.obj
        ((a.app ⟨b⟩).toFunctor.obj k)) ≫
      𝟙 (((Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor).app ⟨b⟩).toFunctor.obj
        ((a.app ⟨b⟩).toFunctor.obj k)) =
    (Gamma.hom.as.app ⟨b⟩).toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj k)
  simp only [Category.id_comp, Category.comp_id]

-- The lift `sigma : h_T → X ×_Y h_T` of the pair `(s ∘ a, 1_T)` into the `2`-fibre
-- product: the square of `sigma` over `s` (with `a` and `pr1`) is `2`-Cartesian.
set_option backward.isDefEq.respectTransparency false in
theorem isTwoCartesian_lift_of_section {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom X Y) (s : StackInGroupoids.Hom Y X)
    (h : s.vcomp q = Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    {T : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack T) Y) :
    IsTwoCartesian (A := schemeStack T) (B := twoFibreProductStack q a) (C := Y) (D := X)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
        (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
        (sectionLiftCell q s (eqToIso h) a) :
          StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack q a))
      a
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1} q a :
          StackInGroupoids.Hom (twoFibreProductStack q a) X)
      s := by
  refine isTwoCartesian_of_lift_isEquivalence _ _ _ _
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
      (sectionLiftCell q s (eqToIso h) a)) fun Top => ?_
  let T' : Scheme.{u} := Top.unop
  let σT : Y.toSchPseudofunctor.obj ⟨op T'⟩ ⥤ X.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (s.app ⟨op T'⟩).toFunctor
  let qT : X.toSchPseudofunctor.obj ⟨op T'⟩ ⥤ Y.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (q.app ⟨op T'⟩).toFunctor
  let aT : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩ ⥤ Y.toSchPseudofunctor.obj ⟨op T'⟩ :=
    (a.app ⟨op T'⟩).toFunctor
  let εT : σT ⋙ qT ≅ 𝟭 (Y.toSchPseudofunctor.obj ⟨op T'⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (eqToIso h) ⟨op T'⟩)
  have hT_sub : ∀ (k₁ k₂ : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩),
      Subsingleton (k₁ ⟶ k₂) :=
    fun k₁ k₂ => instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj T) k₁ k₂
  have nat_ε : ∀ {y y' : Y.toSchPseudofunctor.obj ⟨op T'⟩} (μ : y ⟶ y'),
      qT.map (σT.map μ) ≫ (εT.app y').hom = (εT.app y).hom ≫ μ :=
    fun μ => εT.hom.naturality μ
  let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1}
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1} q a) s
    (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id _) (sectionLiftCell q s (eqToIso h) a)) a
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1} q a (a.vcomp s)
      (Pseudofunctor.StrongTrans.id _)
      (sectionLiftCell q s (eqToIso h) a))).app ⟨op T'⟩).toFunctor
  have hτ : ∀ k : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩,
      (L.obj k).iso.hom = 𝟙 _ := fun k => by
    show (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u, u, u + 1}
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1} q a) s
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s (eqToIso h) a)) a
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s (eqToIso h) a)) ⟨op T'⟩ k).hom = 𝟙 _
    rw [TauCeti.Stack.twoFiberProduct.liftIso_hom]
    rfl
  have hK1raw : ∀ k : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩,
      (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s (eqToIso h) a)).app ⟨op T'⟩).toFunctor.obj k).iso.hom =
        (εT.app ((a.app ⟨op T'⟩).toFunctor.obj k)).hom :=
    fun k => sectionLift_iso_hom_eq q s (eqToIso h) a (op T') k
  have hK1 : ∀ k : (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩,
      (L.obj k).fst.iso.hom = (εT.app (aT.obj k)).hom :=
    fun k => hK1raw k
  have hFaith : L.Faithful :=
    ⟨fun {k₁ k₂} f g _ => (hT_sub k₁ k₂).elim f g⟩
  have hFull : L.Full := by
    refine ⟨fun {k₁ k₂} m => ?_⟩
    obtain ⟨⟨u, v, w₁⟩, u₁, w₂⟩ := m
    have hk : k₁ = k₂ := pt_injective (hom_eq (yoneda.obj T) v)
    subst hk
    have hvv : v = 𝟙 k₁ := (hT_sub k₁ k₁).elim _ _
    subst hvv
    rw [hτ] at w₂
    erw [Category.comp_id] at w₂
    erw [Category.id_comp] at w₂
    have hu : u = σT.map u₁ := w₂
    have hw₁ : qT.map u ≫ (εT.app (aT.obj k₁)).hom = (εT.app (aT.obj k₁)).hom := by
      rw [hK1 k₁] at w₁
      have hmid : (a.app ⟨op T'⟩).toFunctor.map (𝟙 k₁) = 𝟙 (aT.obj k₁) :=
        (a.app ⟨op T'⟩).toFunctor.map_id k₁
      rw [hmid] at w₁
      erw [Category.comp_id] at w₁
      exact w₁
    have hu₁ : u₁ = 𝟙 (L.obj k₁).snd := by
      have h1 : (εT.app (L.obj k₁).snd).hom ≫ u₁ = (εT.app (L.obj k₁).snd).hom := by
        have n := nat_ε (y := (L.obj k₁).snd) (y' := (L.obj k₁).snd) u₁
        rw [← n]
        rw [← hu]
        exact hw₁
      calc u₁ = 𝟙 _ ≫ u₁ := (Category.id_comp u₁).symm
        _ = ((εT.app (L.obj k₁).snd).inv ≫ (εT.app (L.obj k₁).snd).hom) ≫ u₁ := by
            rw [Iso.inv_hom_id]
            rfl
        _ = (εT.app (L.obj k₁).snd).inv ≫ (εT.app (L.obj k₁).snd).hom := by
            rw [Category.assoc, h1]
        _ = 𝟙 _ := Iso.inv_hom_id _
    have hu' : u = 𝟙 (σT.obj (aT.obj k₁)) := by
      rw [hu, hu₁]
      exact σT.map_id _
    refine ⟨𝟙 k₁, ?_⟩
    have hfst : (L.map (𝟙 k₁)).fst = ⟨u, 𝟙 k₁, w₁⟩ :=
      CategoricalPullback.hom_ext
        (by
          have h1 : (L.map (𝟙 k₁)).fst.fst = 𝟙 (σT.obj (aT.obj k₁)) := by
            rw [CategoryTheory.Functor.map_id]
            simp only [CategoricalPullback.id_fst, CategoricalPullback.id_snd]
            congr 1
          exact h1.trans hu'.symm)
        (by
          change (L.map (𝟙 k₁)).fst.snd = 𝟙 k₁
          rw [CategoryTheory.Functor.map_id]
          simp only [CategoricalPullback.id_fst, CategoricalPullback.id_snd]
          rfl)
    exact CategoricalPullback.hom_ext hfst (by
      change (L.map (𝟙 k₁)).snd = u₁
      rw [hu₁, CategoryTheory.Functor.map_id]
      simp)
  have hEss : L.EssSurj :=
    ⟨fun z => by
      obtain ⟨⟨x, k₀, θ⟩, y, ψ⟩ := z
      let y₀ := aT.obj k₀
      let ε₀ := (εT.app y₀).hom
      let V : y₀ ≅ y := θ.symm ≪≫ qT.mapIso ψ ≪≫ εT.app y
      let iₓ : σT.obj y₀ ≅ x := (σT.mapIso V) ≪≫ ψ.symm
      have hVh : V.hom = θ.inv ≫ qT.map ψ.hom ≫ (εT.app y).hom := rfl
      have hψiso : qT.map ψ.hom ≫ qT.map ψ.inv = 𝟙 _ := by
        have h := congrArg qT.map (Iso.hom_inv_id ψ)
        simpa using h
      have hVM : qT.map (σT.map V.hom) =
          (ε₀ ≫ V.hom) ≫ (εT.app y).inv := by
        have n := nat_ε V.hom
        calc qT.map (σT.map V.hom)
            = (qT.map (σT.map V.hom) ≫ (εT.app y).hom) ≫ (εT.app y).inv := by
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = (ε₀ ≫ V.hom) ≫ (εT.app y).inv := by
              rw [n]
      have hix : iₓ.hom = σT.map V.hom ≫ ψ.inv := rfl
      have wᵢ : qT.map iₓ.hom ≫ θ.hom = ε₀ := by
        erw [hix, Functor.map_comp, hVM, hVh]
        simp only [Category.assoc]
        rw [← Category.assoc (εT.app y).hom (εT.app y).inv (qT.map ψ.inv ≫ θ.hom),
          Iso.hom_inv_id, Category.id_comp]
        rw [← Category.assoc (qT.map ψ.hom) (qT.map ψ.inv) θ.hom, hψiso, Category.id_comp]
        rw [Iso.inv_hom_id θ]
        change ε₀ ≫ 𝟙 y₀ = ε₀
        exact Category.comp_id ε₀
      let iP : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1} q a (a.vcomp s)
          (Pseudofunctor.StrongTrans.id _)
          (sectionLiftCell q s (eqToIso h) a)).app ⟨op T'⟩).toFunctor.obj k₀ ≅
          (⟨x, k₀, θ⟩ : (twoFibreProductStack q a).toSchPseudofunctor.obj ⟨op T'⟩) :=
        CategoricalPullback.mkIso iₓ (Iso.refl k₀) (by
          erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, hK1raw k₀]
          exact wᵢ)
      refine ⟨k₀, ⟨?_⟩⟩
      refine CategoricalPullback.mkIso iP V ?_
      change iₓ.hom ≫ ψ.hom = 𝟙 (σT.obj y₀) ≫ σT.map V.hom
      rw [Category.id_comp, hix, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  exact ⟨hFaith, hFull, hEss⟩

end HodgeAtoms.Stack

