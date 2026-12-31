module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_geometric_point_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoricalPullback

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A fibrewise equivalence of stacks preserves dimension at geometric points. -/
@[blueprint "fiberwise_equiv_preserves_dimension_at"]
theorem hasDimensionAt_of_isFiberwiseEquiv
    {S : Scheme.{u}} {X Y : StackOver S} (e : StackOver.Hom X Y)
    (he : e.left.IsFiberwiseEquiv) {d : ℤ}
    (hX : ∀ x : GeometricPoint X.X, HasDimensionAt X x d) :
    ∀ y : GeometricPoint Y.X, HasDimensionAt Y y d := by
  intro y
  let eF : StackInGroupoids.Hom X.X Y.X := e.left
  -- componentwise equivalence and its inverse
  have heT : ∀ T' : Scheme.{u},
      ((e.left.app (.mk (op T'))).toFunctor).IsEquivalence :=
    fun T' => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T'
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e.left
  have hEinv : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (E.inv.app a).toFunctor.IsEquivalence := by
    rintro ⟨⟨T'⟩⟩
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    have hT := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he T'
    exact (Functor.asEquivalence _).symm.isEquivalence_functor
  -- the geometric point of `X` lying over `y`, from essential surjectivity
  obtain ⟨xpoint, hβ⟩ := fiberwise_equiv_geometric_point_iso eF he y
  let x : GeometricPoint X.X := { K := y.K, point := xpoint }
  have β : (xpoint ≫ eF) ≅ y.point := hβ.some
  -- the `X`-side dimension data at `x`
  have hXx := hX x
  rw [hasDimensionAt_def] at hXx
  obtain ⟨A, hA, u, φ, R, ξ, hφ, a, b, hdimU, hspace, hab⟩ := hXx
  -- the 2-fibre product iso on the `f`-side of a strong-transformation iso
  have hMapIso : ∀ {F G H : SchPseudofunctor.{u}} (f' : F.StrongTrans G) (g' : H.StrongTrans G)
      {a b : Scheme.{u}ᵒᵖ} (v : a ⟶ b)
      (x : CategoricalPullback (f'.app ⟨a⟩).toFunctor (g'.app ⟨a⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} f' g' v).obj x).iso.hom =
        (f'.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
          (G.map v.toLoc).toFunctor.map x.iso.hom ≫
          (g'.naturality v.toLoc).inv.toNatTrans.app x.snd := by
    intro F G H f' g' a b v x
    exact TauCeti.Stack.twoFiberProduct.mapIso_hom f' g' v x
  -- the matching iso on the composite side (for the postcomposition transport)
  have hCompNatInv : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H)
      {a b : Scheme.{u}ᵒᵖ} (v : a ⟶ b) (x : F.obj ⟨a⟩),
      ((f ≫ g).naturality v.toLoc).inv.toNatTrans.app x =
        (g.naturality v.toLoc).inv.toNatTrans.app ((f.app ⟨a⟩).toFunctor.obj x) ≫
          (g.app ⟨b⟩).toFunctor.map ((f.naturality v.toLoc).inv.toNatTrans.app x) := by
    intro F G H f g a b v x
    let I₁ := (Cat.Hom.toNatIso ((f ≫ g).naturality v.toLoc)).app x
    let I₂ := (Cat.Hom.toNatIso (g.naturality v.toLoc)).app ((f.app ⟨a⟩).toFunctor.obj x)
    let I₃ := (g.app ⟨b⟩).toFunctor.mapIso ((Cat.Hom.toNatIso (f.naturality v.toLoc)).app x)
    have hhom : I₁.hom = I₃.hom ≫ I₂.hom :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app f g v.toLoc x
    have hiso : I₁ = I₃ ≪≫ I₂ := Iso.ext hhom
    exact congrArg Iso.inv hiso
  -- the functor transporting a categorical pullback along an iso of the `f` transformation
  let mkΘ : ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun {F G f₁ f₂ α} {T'} t b =>
      let αb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩)
      { obj := fun x => ⟨x.fst, x.snd, ((αb b).app x.fst).symm ≪≫ x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            dsimp
            rw [← Category.assoc, (αb b).inv.naturality k.fst, Category.assoc, k.w,
              Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
  let mkΘ' : ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (f₂.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f₁.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun {F G f₁ f₂ α} {T'} t b =>
      let αb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩)
      { obj := fun x => ⟨x.fst, x.snd, (αb b).app x.fst ≪≫ x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            dsimp
            rw [← Category.assoc, (αb b).hom.naturality k.fst, Category.assoc, k.w,
              Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
  have hΘEquiv : ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (b : Scheme.{u}ᵒᵖ),
      (mkΘ α t b).IsEquivalence := by
    intro F G f₁ f₂ α T' t b
    exact
      (CategoryTheory.Equivalence.mk (mkΘ α t b) (mkΘ' α t b)
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp [mkΘ, mkΘ']))
          (fun k => by
            apply CategoricalPullback.hom_ext <;> simp [mkΘ, mkΘ']))
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp [mkΘ, mkΘ']))
          (fun k => by
            apply CategoricalPullback.hom_ext <;> simp [mkΘ, mkΘ']))).isEquivalence_functor
  have hΘNat : ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u+1, u} f₁ t v ⋙ mkΘ α t b' ≅ mkΘ α t b ⋙ TauCeti.Stack.twoFiberProduct.map.{u+1, u} f₂ t v := by
    intro F G f₁ f₂ α T' t b b' v
    let αb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩)
    refine NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp [mkΘ]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        rw [hMapIso, hMapIso]
        dsimp
        rw [CategoryTheory.Functor.map_comp]
        have hmod := congrArg (fun m => m.toNatTrans.app x.fst) (α.inv.as.naturality v.toLoc)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
        have hαinv : ∀ (c : Scheme.{u}ᵒᵖ) (y : F.obj ⟨c⟩),
            (αb c).inv.app y = (α.inv.as.app ⟨c⟩).toNatTrans.app y := fun c y => by
          simp [αb, Pseudofunctor.StrongTrans.isoApp_inv]
        rw [hαinv b x.fst, hαinv b' ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} f₁ t v).obj x).fst]
        change (f₂.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
            ((G.map v.toLoc).toFunctor.map ((α.inv.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
              (G.map v.toLoc).toFunctor.map x.iso.hom) ≫
            (t.naturality v.toLoc).inv.toNatTrans.app x.snd =
          ((α.inv.as.app ⟨b'⟩).toNatTrans.app ((F.map v.toLoc).toFunctor.obj x.fst) ≫
            (f₁.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
              (G.map v.toLoc).toFunctor.map x.iso.hom ≫
              (t.naturality v.toLoc).inv.toNatTrans.app x.snd)
        simp only [← Category.assoc]
        rw [hmod]))
      (fun k => by
        apply CategoricalPullback.hom_ext
        · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
          erw [Category.comp_id, Category.id_comp]; rfl
        · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
          erw [Category.comp_id, Category.id_comp]; rfl)
  -- `SpaceRep` transports along an iso of the `f` strong transformation
  let ofIsoF : ∀ {F G : SchPseudofunctor.{u}} {f₁ f₂ : F ⟶ G} (α : f₁ ≅ f₂) {T' : Scheme.{u}}
      {t : (schemeStack T').toSchPseudofunctor ⟶ G},
      SpaceRep f₁ t → SpaceRep f₂ t :=
    fun {F G f₁ f₂ α} {T'} {t} R =>
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ mkΘ α t b
        isEquivalence := fun b =>
          have := R.isEquivalence b
          have := hΘEquiv α t b
          inferInstance
        naturality := fun v =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality v) (mkΘ α t _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hΘNat α t v) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
  -- the functor transporting a categorical pullback along an iso of the test-point transformation
  let mkΨ : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      {t₁ t₂ : (schemeStack T').toSchPseudofunctor ⟶ G} (β : t₁ ≅ t₂) (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
    fun {F G} f {T'} {t₁ t₂} β b =>
      let βb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩)
      { obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ (βb b).app x.snd⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            dsimp
            rw [← Category.assoc, k.w, Category.assoc, (βb b).hom.naturality k.snd,
              ← Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
  let mkΨ' : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      {t₁ t₂ : (schemeStack T').toSchPseudofunctor ⟶ G} (β : t₁ ≅ t₂) (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor :=
    fun {F G} f {T'} {t₁ t₂} β b =>
      let βb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩)
      { obj := fun x => ⟨x.fst, x.snd, x.iso ≪≫ ((βb b).app x.snd).symm⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            dsimp
            rw [← Category.assoc, k.w, Category.assoc, (βb b).inv.naturality k.snd,
              ← Category.assoc]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
  have hΨEquiv : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      {t₁ t₂ : (schemeStack T').toSchPseudofunctor ⟶ G} (β : t₁ ≅ t₂) (b : Scheme.{u}ᵒᵖ),
      (mkΨ f β b).IsEquivalence := by
    intro F G f T' t₁ t₂ β b
    exact
      (CategoryTheory.Equivalence.mk (mkΨ f β b) (mkΨ' f β b)
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp [mkΨ, mkΨ']))
          (fun k => by
            apply CategoricalPullback.hom_ext <;> simp [mkΨ, mkΨ']))
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp [mkΨ, mkΨ']))
          (fun k => by
            apply CategoricalPullback.hom_ext <;> simp [mkΨ, mkΨ']))).isEquivalence_functor
  have hΨNat : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      {t₁ t₂ : (schemeStack T').toSchPseudofunctor ⟶ G} (β : t₁ ≅ t₂)
      {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u+1, u} f t₁ v ⋙ mkΨ f β b' ≅ mkΨ f β b ⋙ TauCeti.Stack.twoFiberProduct.map.{u+1, u} f t₂ v := by
    intro F G f T' t₁ t₂ β b b' v
    let βb (b : Scheme.{u}ᵒᵖ) := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨b⟩)
    refine NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        dsimp [mkΨ]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        rw [hMapIso, hMapIso]
        dsimp
        rw [CategoryTheory.Functor.map_comp]
        have hmod := congrArg (fun m => m.toNatTrans.app x.snd) (β.hom.as.naturality v.toLoc)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hmod
        have hβhom : ∀ (c : Scheme.{u}ᵒᵖ) (y : (schemeStack T').toSchPseudofunctor.obj ⟨c⟩),
            (βb c).hom.app y = (β.hom.as.app ⟨c⟩).toNatTrans.app y := fun c y => by
          simp [βb, Pseudofunctor.StrongTrans.isoApp_hom]
        rw [hβhom b, hβhom b']
        have hT1i : (t₁.naturality v.toLoc).inv.toNatTrans.app x.snd ≫
            (t₁.naturality v.toLoc).hom.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app (t₁.naturality v.toLoc) x.snd
        have hT2h : (t₂.naturality v.toLoc).hom.toNatTrans.app x.snd ≫
            (t₂.naturality v.toLoc).inv.toNatTrans.app x.snd = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app (t₂.naturality v.toLoc) x.snd
        have hkey : (t₁.naturality v.toLoc).inv.toNatTrans.app x.snd ≫
              (β.hom.as.app ⟨b'⟩).toNatTrans.app
                ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} f t₁ v).obj x).snd =
            (G.map v.toLoc).toFunctor.map ((β.hom.as.app ⟨b⟩).toNatTrans.app x.snd) ≫
              (t₂.naturality v.toLoc).inv.toNatTrans.app x.snd := by
          have this := congrArg
            (fun m => (t₁.naturality v.toLoc).inv.toNatTrans.app x.snd ≫ m ≫
              (t₂.naturality v.toLoc).inv.toNatTrans.app x.snd) hmod
          simp only [← Category.assoc] at this
          simp only [Category.assoc] at this
          rw [hT2h, Category.comp_id] at this
          simp only [← Category.assoc] at this
          rw [hT1i, Category.id_comp] at this
          exact this
        simp only [Category.assoc]
        rw [hkey]))
      (fun k => by
        apply CategoricalPullback.hom_ext
        · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
          erw [Category.comp_id, Category.id_comp]; rfl
        · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
          erw [Category.comp_id, Category.id_comp]; rfl)
  -- `SpaceRep` transports along an iso of the test-point strong transformation
  let ofIsoT : ∀ {F G : SchPseudofunctor.{u}} {f : F ⟶ G} {T' : Scheme.{u}}
      {t₁ t₂ : (schemeStack T').toSchPseudofunctor ⟶ G} (β : t₁ ≅ t₂),
      SpaceRep f t₁ → SpaceRep f t₂ :=
    fun {F G f} {T'} {t₁ t₂} β R =>
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ mkΨ f β b
        isEquivalence := fun b =>
          have := R.isEquivalence b
          have := hΨEquiv f β b
          inferInstance
        naturality := fun v =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality v) (mkΨ f β _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hΨNat f β v) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
  -- the functor pulling back along postcomposition with a fibrewise equivalence
  let mkΨpost : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (g : G ⟶ H)
      (hg : ∀ a, (g.app a).toFunctor.IsEquivalence) (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback ((f ≫ g).app ⟨b⟩).toFunctor ((t ≫ g).app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    fun {F G H} f {T'} t g hg b =>
      have : ∀ a, (g.app a).toFunctor.IsEquivalence := hg
      { obj := fun x => ⟨x.fst, x.snd, (g.app ⟨b⟩).toFunctor.preimageIso x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            apply (g.app ⟨b⟩).toFunctor.map_injective
            simpa [CategoryTheory.Functor.map_comp] using k.w⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
  let mkΦpost : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (g : G ⟶ H)
      (hg : ∀ a, (g.app a).toFunctor.IsEquivalence) (b : Scheme.{u}ᵒᵖ),
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((f ≫ g).app ⟨b⟩).toFunctor ((t ≫ g).app ⟨b⟩).toFunctor :=
    fun {F G H} f {T'} t g hg b =>
      have : ∀ a, (g.app a).toFunctor.IsEquivalence := hg
      { obj := fun x => ⟨x.fst, x.snd, (g.app ⟨b⟩).toFunctor.mapIso x.iso⟩
        map := fun {x y} k =>
          ⟨k.fst, k.snd, by
            change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map k.fst) ≫
                (g.app ⟨b⟩).toFunctor.map y.iso.hom =
              (g.app ⟨b⟩).toFunctor.map x.iso.hom ≫
                (g.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, k.w]⟩
        map_id := fun x => by
          apply CategoricalPullback.hom_ext <;> rfl
        map_comp := fun k l => by
          apply CategoricalPullback.hom_ext <;> rfl }
  have hΨpostEquiv : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (g : G ⟶ H)
      (hg : ∀ a, (g.app a).toFunctor.IsEquivalence) (b : Scheme.{u}ᵒᵖ),
      (mkΨpost f t g hg b).IsEquivalence := by
    intro F G H f T' t g hg b
    have : ∀ a, (g.app a).toFunctor.IsEquivalence := hg
    exact
      (CategoryTheory.Equivalence.mk (mkΨpost f t g hg b) (mkΦpost f t g hg b)
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            exact CategoryTheory.Functor.map_preimage (g.app ⟨b⟩).toFunctor x.iso.hom))
          (fun k => by
            apply CategoricalPullback.hom_ext
            · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
              erw [Category.comp_id, Category.id_comp]; rfl
            · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
              erw [Category.comp_id, Category.id_comp]; rfl))
        (NatIso.ofComponents
          (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            exact (CategoryTheory.Functor.preimage_map (F := (g.app ⟨b⟩).toFunctor) x.iso.hom).symm))
          (fun k => by
            apply CategoricalPullback.hom_ext
            · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
              erw [Category.comp_id, Category.id_comp]; rfl
            · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
              erw [Category.comp_id, Category.id_comp]; rfl))).isEquivalence_functor
  have hΨpostNat : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) {T' : Scheme.{u}}
      (t : (schemeStack T').toSchPseudofunctor ⟶ G) (g : G ⟶ H)
      (hg : ∀ a, (g.app a).toFunctor.IsEquivalence) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      TauCeti.Stack.twoFiberProduct.map.{u+1, u} (f ≫ g) (t ≫ g) v ⋙ mkΨpost f t g hg b' ≅
        mkΨpost f t g hg b ⋙ TauCeti.Stack.twoFiberProduct.map.{u+1, u} f t v := by
    intro F G H f T' t g hg b b' v
    have : ∀ a, (g.app a).toFunctor.IsEquivalence := hg
    refine NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        apply (g.app ⟨b'⟩).toFunctor.map_injective
        change (g.app ⟨b'⟩).toFunctor.map
            ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} f t v).obj ((mkΨpost f t g hg b).obj x)).iso.hom =
          (g.app ⟨b'⟩).toFunctor.map
            ((g.app ⟨b'⟩).toFunctor.preimage
              ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} (f ≫ g) (t ≫ g) v).obj x).iso.hom)
        have hpre : (g.app ⟨b'⟩).toFunctor.map
            ((g.app ⟨b'⟩).toFunctor.preimage
              ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} (f ≫ g) (t ≫ g) v).obj x).iso.hom) =
            ((TauCeti.Stack.twoFiberProduct.map.{u+1, u} (f ≫ g) (t ≫ g) v).obj x).iso.hom :=
          CategoryTheory.Functor.map_preimage (g.app ⟨b'⟩).toFunctor _
        rw [hpre, hMapIso, hMapIso]
        dsimp [mkΨpost]
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app f g v.toLoc x.fst]
        rw [hCompNatInv t g v x.snd]
        have hgnat := (g.naturality v.toLoc).hom.toNatTrans.naturality
          ((g.app ⟨b⟩).toFunctor.preimage x.iso.hom)
        dsimp at hgnat
        erw [CategoryTheory.Functor.map_preimage] at hgnat
        have hmid : (g.naturality v.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst) ≫
            (H.map v.toLoc).toFunctor.map x.iso.hom ≫
            (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) =
            (g.app ⟨b'⟩).toFunctor.map ((G.map v.toLoc).toFunctor.map
              ((g.app ⟨b⟩).toFunctor.preimage x.iso.hom)) := by
          erw [← Category.assoc, ← hgnat, Category.assoc]
          have hinv : (g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) ≫
              (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd) = 𝟙 _ :=
            ((Cat.Hom.toNatIso (g.naturality v.toLoc)).app ((t.app ⟨b⟩).toFunctor.obj x.snd)).hom_inv_id
          erw [hinv, Category.comp_id]
        change (g.app ⟨b'⟩).toFunctor.map ((f.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
            (g.app ⟨b'⟩).toFunctor.map
              ((G.map v.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.preimage x.iso.hom)) ≫
            (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app x.snd) = _
        erw [← hmid]
        repeat erw [Category.assoc]))
      (fun k => by
        apply CategoricalPullback.hom_ext
        · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst]
          erw [Category.comp_id, Category.id_comp]; rfl
        · erw [CategoricalPullback.comp_snd, CategoricalPullback.comp_snd]
          erw [Category.comp_id, Category.id_comp]; rfl)
  -- `SpaceRep` transports along postcomposition with a fibrewise equivalence
  let spaceRepOfPostcompEquiv :
      ∀ {F G H : SchPseudofunctor.{u}} {f : F ⟶ G} {T' : Scheme.{u}}
        {t : (schemeStack T').toSchPseudofunctor ⟶ G} (g : G ⟶ H)
        (hg : ∀ a, (g.app a).toFunctor.IsEquivalence),
        SpaceRep (f ≫ g) (t ≫ g) → SpaceRep f t :=
    fun {F G H} {f} {T'} {t} g hg R =>
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ mkΨpost f t g hg b
        isEquivalence := fun b =>
          have := R.isEquivalence b
          have := hΨpostEquiv f t g hg b
          inferInstance
        naturality := fun v =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality v) (mkΨpost f t g hg _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hΨpostNat f t g hg v) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
  let eInv : Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := E.inv
  -- the composite iso `A.map ≅ (A.map ≫ eF) ≫ eInv` and `xpoint ≅ y.point ≫ eInv`
  have hYGrp : IsGroupoidValued Y.X.toSchPseudofunctor := fun T => Y.X.isGroupoid T
  let aMap : (schemeStack A.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := A.map
  let α : aMap ≅ (aMap ≫ eF) ≫ eInv :=
    (ρ_ aMap).symm ≪≫ Bicategory.whiskerLeftIso aMap E.unit ≪≫ (α_ aMap eF eInv).symm
  let δ' : xpoint ≅ y.point ≫ eInv :=
    (ρ_ xpoint).symm ≪≫ Bicategory.whiskerLeftIso xpoint E.unit ≪≫
      (α_ xpoint eF eInv).symm ≪≫ Bicategory.whiskerRightIso β eInv
  -- the transported atlas on the `Y`-side
  let A' : SmoothAtlas Y.X.toSchPseudofunctor :=
    { U := A.U
      map := aMap ≫ eF
      isSmooth := by
        refine ⟨A.isSmooth.1, hYGrp, fun T t => ?_⟩
        obtain ⟨R, hR⟩ := A.isSmooth.2.2 T (t ≫ eInv)
        let R' : SpaceRep (aMap ≫ eF) t :=
          spaceRepOfPostcompEquiv eInv hEinv (ofIsoF α R)
        have htoBase : R'.toBase = R.toBase := by ext b x; rfl
        exact ⟨R', htoBase.symm ▸ hR⟩
      isSurjective := by
        refine ⟨A.isSurjective.1, hYGrp, fun T t => ?_⟩
        obtain ⟨R, hR⟩ := A.isSurjective.2.2 T (t ≫ eInv)
        let R' : SpaceRep (aMap ≫ eF) t :=
          spaceRepOfPostcompEquiv eInv hEinv (ofIsoF α R)
        have htoBase : R'.toBase = R.toBase := by ext b x; rfl
        exact ⟨R', htoBase.symm ▸ hR⟩ }
  -- the transported representation over the geometric point `y`
  let R₂ : SpaceRep (aMap ≫ eF) y.point :=
    spaceRepOfPostcompEquiv eInv hEinv (ofIsoT δ' (ofIsoF α R))
  obtain ⟨hφiso⟩ := hφ
  let Sb : Scheme.{u}ᵒᵖ := op (Spec (CommRingCat.of y.K))
  let triple0 : CategoricalPullback (aMap.app (.mk Sb)).toFunctor
      (xpoint.app (.mk Sb)).toFunctor :=
    { fst := ULift.up (Discrete.mk u), snd := ULift.up (Discrete.mk (𝟙 _)), iso := φ }
  let φ' : (A'.map.app (.mk Sb)).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
      (y.point.app (.mk Sb)).toFunctor.obj (ULift.up (Discrete.mk (𝟙 _))) :=
    ((mkΨpost (aMap ≫ eF) y.point eInv hEinv Sb).obj
      ((mkΨ ((aMap ≫ eF) ≫ eInv) δ' Sb).obj ((mkΘ α xpoint Sb).obj triple0))).iso
  let J : (R₂.equiv Sb).obj (ULift.up (Discrete.mk ξ)) ≅
      { fst := ULift.up (Discrete.mk u), snd := ULift.up (Discrete.mk (𝟙 _)), iso := φ' } :=
    (mkΨpost (aMap ≫ eF) y.point eInv hEinv Sb).mapIso
      ((mkΨ ((aMap ≫ eF) ≫ eInv) δ' Sb).mapIso ((mkΘ α xpoint Sb).mapIso hφiso))
  rw [hasDimensionAt_def]
  refine ⟨A', ?_, u, φ', R₂, ξ, ⟨J⟩, a, b, ?_, ?_, hab⟩
  · change LocallyOfFiniteType (Y.str ((e.left.app (.mk (op A.U))).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 A.U))))))
    rw [StackOver.Hom.str_app e]
    exact hA
  · exact hdimU
  · exact hspace

end HodgeAtoms.Stack
