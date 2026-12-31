module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

/-!
# The diagonal of a 2-fibre product of algebraic stacks is representable

Step of `def.stack_layer.users.normal_cone.artin_stack` (Stacks Project, Lemma 94.14.2, Tag 04TF).
The `Isom`-sheaf of `X x_Y Z` is the cartesian square of the `Isom`-sheaves of `X`, `Y`, `Z`,
so every map from a scheme stack to `X x_Y Z` is representable by algebraic spaces. The proof
is carried over from the earlier attempt (run agy-1124-j89v), whose diagonal half compiled;
its atlas half did not and is not reused.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If `X`, `Y`, `Z` are algebraic stacks and `f : X ⟶ Y`, `g : Z ⟶ Y` are morphisms of stacks,
every map from the stack of a scheme to the 2-fibre product stack `twoFibreProductStack f g`
is representable by algebraic spaces (its diagonal is representable). -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_diagonal"]
theorem twoFibreProduct_diagonal_representable {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Z Y)
    (hX : IsAlgebraicStack X) (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z)
    (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack f g)) :
    IsRepresentableWith (fun _ _ _ => True) a := by
  open Bicategory Limits Opposite TauCeti.AlgebraicGeometry.Spaces in
  open scoped Pseudofunctor.StrongTrans in
  have hsubPresheaf : ∀ (F : SchemePresheaf.{u}) (b : Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩), Subsingleton (x ⟶ y) := by
    intro F b x y
    rcases b with ⟨T⟩
    exact inferInstance
  have hvcomp_nat_hom : ∀ {F G H : SchPseudofunctor.{u}} (p : F ⟶ G) (q : G ⟶ H)
      {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : F.obj ⟨b⟩),
      ((p ≫ q).naturality v.toLoc).hom.toNatTrans.app x =
        (q.app ⟨b'⟩).toFunctor.map ((p.naturality v.toLoc).hom.toNatTrans.app x) ≫
          (q.naturality v.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj x) := by
    intro F G H p q b b' v x
    change 𝟙 _ ≫ (q.app ⟨b'⟩).toFunctor.map ((p.naturality v.toLoc).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (q.naturality v.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj x) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hvcomp_nat_inv : ∀ {F G H : SchPseudofunctor.{u}} (p : F ⟶ G) (q : G ⟶ H)
      {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : F.obj ⟨b⟩),
      ((p ≫ q).naturality v.toLoc).inv.toNatTrans.app x =
        (q.naturality v.toLoc).inv.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj x) ≫
          (q.app ⟨b'⟩).toFunctor.map ((p.naturality v.toLoc).inv.toNatTrans.app x) := by
    intro F G H p q b b' v x
    have hi : IsIso (((p ≫ q).naturality v.toLoc).hom.toNatTrans.app x) :=
      ⟨((p ≫ q).naturality v.toLoc).inv.toNatTrans.app x,
        Cat.Hom.hom_inv_id_toNatTrans_app _ _, Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
    apply (cancel_mono (((p ≫ q).naturality v.toLoc).hom.toNatTrans.app x)).1
    have h1 := Cat.Hom.inv_hom_id_toNatTrans_app ((p ≫ q).naturality v.toLoc) x
    have h2 := Cat.Hom.inv_hom_id_toNatTrans_app (q.naturality v.toLoc) ((p.app ⟨b⟩).toFunctor.obj x)
    have h3 : (q.naturality v.toLoc).inv.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj x) ≫
        (q.naturality v.toLoc).hom.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj x) =
      ((q.naturality v.toLoc).inv.toNatTrans.app ((p.app ⟨b⟩).toFunctor.obj x) ≫
        (q.app ⟨b'⟩).toFunctor.map ((p.naturality v.toLoc).inv.toNatTrans.app x)) ≫
      ((p ≫ q).naturality v.toLoc).hom.toNatTrans.app x := by
      rw [hvcomp_nat_hom]
      erw [Category.assoc, ← Category.assoc ((q.app ⟨b'⟩).toFunctor.map _),
        ← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app (p.naturality v.toLoc) x,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    exact h1.trans (h2.symm.trans h3)
  refine ⟨(schemeStack U).isGroupoid, (twoFibreProductStack f g).isGroupoid, fun T t => ?_⟩
  let a₁ : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    a ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let a₂ : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    a ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let t₁ : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let t₂ : (schemeStack T).toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
    t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  obtain ⟨RX, -⟩ := (hX.diagonal U a₁).2.2 T t₁
  obtain ⟨RZ, -⟩ := (hZ.diagonal U a₂).2.2 T t₂
  obtain ⟨RY, -⟩ := (hY.diagonal U (a₁ ≫ f)).2.2 T (t₂ ≫ g)
  let toY₁ (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a₁.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((a₁ ≫ f).app ⟨b⟩).toFunctor ((t₂ ≫ g).app ⟨b⟩).toFunctor :=
    { obj c₁ :=
        { fst := c₁.fst
          snd := c₁.snd
          iso := (f.app ⟨b⟩).toFunctor.mapIso c₁.iso ≪≫
            ((t.app ⟨b⟩).toFunctor.obj c₁.snd).iso }
      map {c₁ c₁'} k :=
        { fst := k.fst
          snd := k.snd
          w := by
            change (f.app ⟨b⟩).toFunctor.map ((a₁.app ⟨b⟩).toFunctor.map k.fst) ≫
                (f.app ⟨b⟩).toFunctor.map c₁'.iso.hom ≫ ((t.app ⟨b⟩).toFunctor.obj c₁'.snd).iso.hom =
              ((f.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫ ((t.app ⟨b⟩).toFunctor.obj c₁.snd).iso.hom) ≫
                (g.app ⟨b⟩).toFunctor.map ((t₂.app ⟨b⟩).toFunctor.map k.snd)
            erw [← Category.assoc, ← Functor.map_comp, k.w, Functor.map_comp, Category.assoc,
              Category.assoc]
            exact congrArg ((f.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫ ·)
              ((t.app ⟨b⟩).toFunctor.map k.snd).w }
      map_id _ := by apply CategoricalPullback.hom_ext <;> rfl
      map_comp _ _ := by apply CategoricalPullback.hom_ext <;> rfl }
  let toY₂ (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback ((a₁ ≫ f).app ⟨b⟩).toFunctor ((t₂ ≫ g).app ⟨b⟩).toFunctor :=
    { obj c₂ :=
        { fst := c₂.fst
          snd := c₂.snd
          iso := ((a.app ⟨b⟩).toFunctor.obj c₂.fst).iso ≪≫
            (g.app ⟨b⟩).toFunctor.mapIso c₂.iso }
      map {c₂ c₂'} k :=
        { fst := k.fst
          snd := k.snd
          w := by
            change (f.app ⟨b⟩).toFunctor.map ((a₁.app ⟨b⟩).toFunctor.map k.fst) ≫
                ((a.app ⟨b⟩).toFunctor.obj c₂'.fst).iso.hom ≫
                  (g.app ⟨b⟩).toFunctor.map c₂'.iso.hom =
              (((a.app ⟨b⟩).toFunctor.obj c₂.fst).iso.hom ≫
                (g.app ⟨b⟩).toFunctor.map c₂.iso.hom) ≫
                (g.app ⟨b⟩).toFunctor.map ((t₂.app ⟨b⟩).toFunctor.map k.snd)
            erw [← Category.assoc, ((a.app ⟨b⟩).toFunctor.map k.fst).w, Category.assoc,
              Category.assoc, ← CategoryTheory.Functor.map_comp, k.w,
              CategoryTheory.Functor.map_comp]
            rfl }
      map_id _ := by apply CategoricalPullback.hom_ext <;> rfl
      map_comp _ _ := by apply CategoricalPullback.hom_ext <;> rfl }
  have htoY₁_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c₁ : CategoricalPullback (a₁.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor),
      Nonempty ((toY₁ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ t₁ v).obj c₁) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a₁ ≫ f) (t₂ ≫ g) v).obj ((toY₁ b).obj c₁)) := by
    intro b b' v c₁
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    simp only [Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    symm
    have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a₁ t₁ v c₁
    have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} (a₁ ≫ f) (t₂ ≫ g) v ((toY₁ b).obj c₁)
    have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f g v ((t.app ⟨b⟩).toFunctor.obj c₁.snd)
    have htw := ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).w
    change (f.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ t₁ v).obj c₁).iso.hom ≫
        ((t.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c₁.snd)).iso.hom =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a₁ ≫ f) (t₂ ≫ g) v).obj ((toY₁ b).obj c₁)).iso.hom
    erw [h1, h2]
    have ha1 : (a₁.naturality v.toLoc).hom.toNatTrans.app c₁.fst =
        ((a.naturality v.toLoc).hom.toNatTrans.app c₁.fst).fst :=
      (hvcomp_nat_hom a (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) v c₁.fst).trans (Category.comp_id _)
    have ht1 : (t₁.naturality v.toLoc).inv.toNatTrans.app c₁.snd =
        ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).fst :=
      (hvcomp_nat_inv t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) v c₁.snd).trans (Category.id_comp _)
    have ht2 : (t₂.naturality v.toLoc).inv.toNatTrans.app c₁.snd =
        ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).snd :=
      (hvcomp_nat_inv t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v c₁.snd).trans (Category.id_comp _)
    have haf := hvcomp_nat_hom a₁ f v c₁.fst
    have htg := hvcomp_nat_inv t₂ g v c₁.snd
    have hfnat := (f.naturality v.toLoc).hom.toNatTrans.naturality c₁.iso.hom
    erw [haf, htg, ha1, ht1, ht2]
    calc (f.app ⟨b'⟩).toFunctor.map
            (((a.naturality v.toLoc).hom.toNatTrans.app c₁.fst).fst ≫
              (X.toSchPseudofunctor.map v.toLoc).toFunctor.map c₁.iso.hom ≫
                ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).fst) ≫
          ((t.app ⟨b'⟩).toFunctor.obj
            (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c₁.snd)).iso.hom
        = (f.app ⟨b'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c₁.fst).fst ≫
            (f.app ⟨b'⟩).toFunctor.map ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map c₁.iso.hom) ≫
            ((f.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).fst ≫
              ((t.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map v.toLoc).toFunctor.obj c₁.snd)).iso.hom) := by
            erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              Category.assoc, Category.assoc]
      _ = (f.app ⟨b'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c₁.fst).fst ≫
            ((f.app ⟨b'⟩).toFunctor.map ((X.toSchPseudofunctor.map v.toLoc).toFunctor.map c₁.iso.hom) ≫
              (f.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c₁.snd).fst) ≫
            (Y.toSchPseudofunctor.map v.toLoc).toFunctor.map ((t.app ⟨b⟩).toFunctor.obj c₁.snd).iso.hom ≫
            (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c₁.snd).snd ≫
            (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).snd := by
            erw [htw, h3, Category.assoc, Category.assoc, Category.assoc]
            rfl
      _ = ((f.app ⟨b'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c₁.fst).fst ≫
            (f.naturality v.toLoc).hom.toNatTrans.app ((a₁.app ⟨b⟩).toFunctor.obj c₁.fst)) ≫
          (Y.toSchPseudofunctor.map v.toLoc).toFunctor.map
            ((f.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫ ((t.app ⟨b⟩).toFunctor.obj c₁.snd).iso.hom) ≫
          (g.naturality v.toLoc).inv.toNatTrans.app ((t₂.app ⟨b⟩).toFunctor.obj c₁.snd) ≫
            (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c₁.snd).snd := by
            erw [hfnat, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
              Category.assoc]
            rfl
  have htoY₂_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
      (c₂ : CategoricalPullback (a₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor),
      Nonempty ((toY₂ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₂ t₂ v).obj c₂) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a₁ ≫ f) (t₂ ≫ g) v).obj ((toY₂ b).obj c₂)) := by
    intro b b' v c₂
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    simp only [Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    symm
    have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a₂ t₂ v c₂
    have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} (a₁ ≫ f) (t₂ ≫ g) v ((toY₂ b).obj c₂)
    have h3 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} f g v ((a.app ⟨b⟩).toFunctor.obj c₂.fst)
    have haw := ((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).w
    change ((a.app ⟨b'⟩).toFunctor.obj (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.obj c₂.fst)).iso.hom ≫
        (g.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₂ t₂ v).obj c₂).iso.hom =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a₁ ≫ f) (t₂ ≫ g) v).obj ((toY₂ b).obj c₂)).iso.hom
    erw [h1, h2]
    have ha1 : (a₁.naturality v.toLoc).hom.toNatTrans.app c₂.fst =
        ((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).fst :=
      (hvcomp_nat_hom a (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) v c₂.fst).trans (Category.comp_id _)
    have ha2 : (a₂.naturality v.toLoc).hom.toNatTrans.app c₂.fst =
        ((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).snd :=
      (hvcomp_nat_hom a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v c₂.fst).trans (Category.comp_id _)
    have ht2 : (t₂.naturality v.toLoc).inv.toNatTrans.app c₂.snd =
        ((t.naturality v.toLoc).inv.toNatTrans.app c₂.snd).snd :=
      (hvcomp_nat_inv t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v c₂.snd).trans (Category.id_comp _)
    have haf := hvcomp_nat_hom a₁ f v c₂.fst
    have htg := hvcomp_nat_inv t₂ g v c₂.snd
    have hgnat := (g.naturality v.toLoc).inv.toNatTrans.naturality c₂.iso.hom
    erw [haf, htg, ha1, ha2, ht2]
    calc ((a.app ⟨b'⟩).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.obj c₂.fst)).iso.hom ≫
          (g.app ⟨b'⟩).toFunctor.map
            (((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).snd ≫
              (Z.toSchPseudofunctor.map v.toLoc).toFunctor.map c₂.iso.hom ≫
                ((t.naturality v.toLoc).inv.toNatTrans.app c₂.snd).snd)
        = (((a.app ⟨b'⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map v.toLoc).toFunctor.obj c₂.fst)).iso.hom ≫
            (g.app ⟨b'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).snd) ≫
          (g.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map v.toLoc).toFunctor.map c₂.iso.hom) ≫
          (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c₂.snd).snd := by
            erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              Category.assoc]
      _ = (f.app ⟨b'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).fst ≫
          (f.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj c₂.fst).fst ≫
          (Y.toSchPseudofunctor.map v.toLoc).toFunctor.map ((a.app ⟨b⟩).toFunctor.obj c₂.fst).iso.hom ≫
          ((g.naturality v.toLoc).inv.toNatTrans.app ((a.app ⟨b⟩).toFunctor.obj c₂.fst).snd ≫
            (g.app ⟨b'⟩).toFunctor.map ((Z.toSchPseudofunctor.map v.toLoc).toFunctor.map c₂.iso.hom)) ≫
          (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c₂.snd).snd := by
            erw [← haw, h3, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
            rfl
      _ = ((f.app ⟨b'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c₂.fst).fst ≫
            (f.naturality v.toLoc).hom.toNatTrans.app ((a₁.app ⟨b⟩).toFunctor.obj c₂.fst)) ≫
          (Y.toSchPseudofunctor.map v.toLoc).toFunctor.map
            (((a.app ⟨b⟩).toFunctor.obj c₂.fst).iso.hom ≫ (g.app ⟨b⟩).toFunctor.map c₂.iso.hom) ≫
          (g.naturality v.toLoc).inv.toNatTrans.app ((t₂.app ⟨b⟩).toFunctor.obj c₂.snd) ≫
            (g.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c₂.snd).snd := by
            erw [← hgnat, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
              Category.assoc]
            rfl
  let φ₁ : RX.space ⟶ RY.space :=
    { app b := TypeCat.ofHom fun x => RY.pointOf ((toY₁ b).obj (RX.objOf x))
      naturality b b' v := by
        ext x
        change RY.pointOf ((toY₁ b').obj (RX.objOf (RX.space.map v x))) =
          RY.space.map v (RY.pointOf ((toY₁ b).obj (RX.objOf x)))
        rw [← RY.pointOf_restrict v ((toY₁ b).obj (RX.objOf x)), RY.pointOf_eq_iff]
        have eRX : RX.objOf (RX.space.map v x) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ t₁ v).obj (RX.objOf x) :=
          (RX.naturality v).app (show ULift.{u + 1} (Discrete (RX.space.obj b)) from ⟨⟨x⟩⟩)
        obtain ⟨eNat⟩ := htoY₁_nat v (RX.objOf x)
        exact ⟨(toY₁ b').mapIso eRX ≪≫ eNat⟩ }
  let φ₂ : RZ.space ⟶ RY.space :=
    { app b := TypeCat.ofHom fun z => RY.pointOf ((toY₂ b).obj (RZ.objOf z))
      naturality b b' v := by
        ext z
        change RY.pointOf ((toY₂ b').obj (RZ.objOf (RZ.space.map v z))) =
          RY.space.map v (RY.pointOf ((toY₂ b).obj (RZ.objOf z)))
        rw [← RY.pointOf_restrict v ((toY₂ b).obj (RZ.objOf z)), RY.pointOf_eq_iff]
        have eRZ : RZ.objOf (RZ.space.map v z) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₂ t₂ v).obj (RZ.objOf z) :=
          (RZ.naturality v).app (show ULift.{u + 1} (Discrete (RZ.space.obj b)) from ⟨⟨z⟩⟩)
        obtain ⟨eNat⟩ := htoY₂_nat v (RZ.objOf z)
        exact ⟨(toY₂ b').mapIso eRZ ≪≫ eNat⟩ }
  have hP : IsAlgebraicSpace (pullback φ₁ φ₂) :=
    isAlgebraicSpace_pullback φ₁ φ₂ RX.isAlgebraicSpace RZ.isAlgebraicSpace RY.isAlgebraicSpace
  have hsub : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) := fun b c d =>
    ⟨fun k₁ k₂ => CategoricalPullback.hom_ext
      ((hsubPresheaf (yoneda.obj U) b c.fst d.fst).elim _ _)
      ((hsubPresheaf (yoneda.obj T) b c.snd d.snd).elim _ _)⟩
  have hgrpAt : ∀ (b : Scheme.{u}ᵒᵖ),
      IsGroupoid (CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := fun b =>
    twoFibreProduct_isGroupoid.{u, u + 1} a t (schemeStack U).isGroupoid (schemeStack T).isGroupoid b.unop
  let objOfP (b : Scheme.{u}ᵒᵖ) (p : (pullback φ₁ φ₂).obj b) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    let x : RX.space.obj b := (pullback.fst φ₁ φ₂).app b p
    let z : RZ.space.obj b := (pullback.snd φ₁ φ₂).app b p
    let hxz : φ₁.app b x = φ₂.app b z :=
      congrArg (fun (m : pullback φ₁ φ₂ ⟶ RY.space) => m.app b p) pullback.condition
    let eY := ((RY.pointOf_eq_iff).1 hxz).some
    let eFst : (RX.objOf x).fst ≅ (RZ.objOf z).fst :=
      ⟨eY.hom.fst, eY.inv.fst,
        congrArg CategoricalPullback.Hom.fst eY.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst eY.inv_hom_id⟩
    let eSnd : (RX.objOf x).snd ≅ (RZ.objOf z).snd :=
      ⟨eY.hom.snd, eY.inv.snd,
        congrArg CategoricalPullback.Hom.snd eY.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd eY.inv_hom_id⟩
    let γ₂ : ((a.app ⟨b⟩).toFunctor.obj (RX.objOf x).fst).snd ≅
        ((t.app ⟨b⟩).toFunctor.obj (RX.objOf x).snd).snd :=
      (a₂.app ⟨b⟩).toFunctor.mapIso eFst ≪≫ (RZ.objOf z).iso ≪≫
        ((t₂.app ⟨b⟩).toFunctor.mapIso eSnd).symm
    ⟨(RX.objOf x).fst, (RX.objOf x).snd,
      CategoricalPullback.mkIso (RX.objOf x).iso γ₂ (by
        change (f.app ⟨b⟩).toFunctor.map (RX.objOf x).iso.hom ≫
            ((t.app ⟨b⟩).toFunctor.obj (RX.objOf x).snd).iso.hom =
          ((a.app ⟨b⟩).toFunctor.obj (RX.objOf x).fst).iso.hom ≫
            (g.app ⟨b⟩).toFunctor.map
              ((a₂.app ⟨b⟩).toFunctor.map eFst.hom ≫ (RZ.objOf z).iso.hom ≫
                (t₂.app ⟨b⟩).toFunctor.map eSnd.inv)
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        have haw := ((a.app ⟨b⟩).toFunctor.map eFst.hom).w
        erw [← Category.assoc, ← Category.assoc, ← haw, Category.assoc]
        have hew := eY.hom.w
        change (f.app ⟨b⟩).toFunctor.map ((a₁.app ⟨b⟩).toFunctor.map eFst.hom) ≫
            (((a.app ⟨b⟩).toFunctor.obj (RZ.objOf z).fst).iso.hom ≫
              (g.app ⟨b⟩).toFunctor.map (RZ.objOf z).iso.hom) =
          ((f.app ⟨b⟩).toFunctor.map (RX.objOf x).iso.hom ≫
            ((t.app ⟨b⟩).toFunctor.obj (RX.objOf x).snd).iso.hom) ≫
            (g.app ⟨b⟩).toFunctor.map ((t₂.app ⟨b⟩).toFunctor.map eSnd.hom) at hew
        erw [Category.assoc, ← Category.assoc ((a.app ⟨b⟩).toFunctor.obj (RZ.objOf z).fst).iso.hom,
          ← Category.assoc ((f.app ⟨b⟩).toFunctor.map ((a₁.app ⟨b⟩).toFunctor.map eFst.hom)),
          hew, Category.assoc, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, eSnd.hom_inv_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id])⟩
  let proj₁ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      CategoricalPullback (a₁.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor :=
    ⟨c.fst, c.snd, (CategoricalPullback.π₁ _ _).mapIso c.iso⟩
  let proj₂ (b : Scheme.{u}ᵒᵖ)
      (c : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
      CategoricalPullback (a₂.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
    ⟨c.fst, c.snd, (CategoricalPullback.π₂ _ _).mapIso c.iso⟩
  have hobjOfP_fst : ∀ (b : Scheme.{u}ᵒᵖ) (p : (pullback φ₁ φ₂).obj b),
      Nonempty (proj₁ b (objOfP b p) ≅ RX.objOf ((pullback.fst φ₁ φ₂).app b p)) :=
    fun _ _ => ⟨Iso.refl _⟩
  have hobjOfP_snd : ∀ (b : Scheme.{u}ᵒᵖ) (p : (pullback φ₁ φ₂).obj b),
      Nonempty (proj₂ b (objOfP b p) ≅ RZ.objOf ((pullback.snd φ₁ φ₂).app b p)) := by
    intro b p
    let x : RX.space.obj b := (pullback.fst φ₁ φ₂).app b p
    let z : RZ.space.obj b := (pullback.snd φ₁ φ₂).app b p
    have hxz : φ₁.app b x = φ₂.app b z :=
      congrArg (fun (m : pullback φ₁ φ₂ ⟶ RY.space) => m.app b p) pullback.condition
    let eY := ((RY.pointOf_eq_iff).1 hxz).some
    let eFst : (RX.objOf x).fst ≅ (RZ.objOf z).fst :=
      ⟨eY.hom.fst, eY.inv.fst,
        congrArg CategoricalPullback.Hom.fst eY.hom_inv_id,
        congrArg CategoricalPullback.Hom.fst eY.inv_hom_id⟩
    let eSnd : (RX.objOf x).snd ≅ (RZ.objOf z).snd :=
      ⟨eY.hom.snd, eY.inv.snd,
        congrArg CategoricalPullback.Hom.snd eY.hom_inv_id,
        congrArg CategoricalPullback.Hom.snd eY.inv_hom_id⟩
    refine ⟨CategoricalPullback.mkIso eFst eSnd ?_⟩
    change (a₂.app ⟨b⟩).toFunctor.map eFst.hom ≫ (RZ.objOf z).iso.hom =
      ((a₂.app ⟨b⟩).toFunctor.map eFst.hom ≫ (RZ.objOf z).iso.hom ≫
        (t₂.app ⟨b⟩).toFunctor.map eSnd.inv) ≫ (t₂.app ⟨b⟩).toFunctor.map eSnd.hom
    simp [← Functor.map_comp, eSnd.inv_hom_id]
  let equivP (b : Scheme.{u}ᵒᵖ) :
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (pullback φ₁ φ₂)).obj ⟨b⟩ ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj p := objOfP b (pt (pullback φ₁ φ₂) p)
      map {p₁ p₂} k := eqToHom (congrArg (objOfP b) (hom_eq (pullback φ₁ φ₂) k))
      map_id _ := by simp
      map_comp _ _ := by simp }
  have hP_ext : ∀ {b : Scheme.{u}ᵒᵖ} {p₁ p₂ : (pullback φ₁ φ₂).obj b},
      (pullback.fst φ₁ φ₂).app b p₁ = (pullback.fst φ₁ φ₂).app b p₂ →
      (pullback.snd φ₁ φ₂).app b p₁ = (pullback.snd φ₁ φ₂).app b p₂ → p₁ = p₂ := by
    intro b p₁ p₂ h1 h2
    rcases b with ⟨B⟩
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h1]
    · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h2]
  have hP_mk : ∀ {b : Scheme.{u}ᵒᵖ} (x : RX.space.obj b) (z : RZ.space.obj b),
      φ₁.app b x = φ₂.app b z →
      ∃ p : (pullback φ₁ φ₂).obj b,
        (pullback.fst φ₁ φ₂).app b p = x ∧ (pullback.snd φ₁ φ₂).app b p = z := by
    intro b x z hxz
    rcases b with ⟨B⟩
    let m : yoneda.obj B ⟶ pullback φ₁ φ₂ :=
      pullback.lift (yonedaEquiv.symm x) (yonedaEquiv.symm z) (by
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, hxz])
    refine ⟨yonedaEquiv m, ?_, ?_⟩
    · rw [← yonedaEquiv_comp]
      simp [m]
    · rw [← yonedaEquiv_comp]
      simp [m]
  have hprojIso : ∀ {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor},
      Nonempty (proj₁ b c ≅ proj₁ b d) → Nonempty (proj₂ b c ≅ proj₂ b d) →
      Nonempty (c ≅ d) := by
    intro b c d ⟨e₁⟩ ⟨e₂⟩
    have hfst : e₁.hom.fst = e₂.hom.fst :=
      (hsubPresheaf (yoneda.obj U) b c.fst d.fst).elim _ _
    have hsnd : e₁.hom.snd = e₂.hom.snd :=
      (hsubPresheaf (yoneda.obj T) b c.snd d.snd).elim _ _
    have := hgrpAt b
    let m : c ⟶ d :=
      { fst := e₁.hom.fst
        snd := e₁.hom.snd
        w := by
          apply CategoricalPullback.hom_ext
          · exact e₁.hom.w
          · rw [hfst, hsnd]
            exact e₂.hom.w }
    exact ⟨asIso m⟩
  have hisEquiv : ∀ b : Scheme.{u}ᵒᵖ, (equivP b).IsEquivalence := by
    intro b
    have := hgrpAt b
    have hfaith : (equivP b).Faithful := ⟨fun {p₁ p₂} _ _ _ =>
      (hsubPresheaf (pullback φ₁ φ₂) b p₁ p₂).elim _ _⟩
    have hfull : (equivP b).Full := ⟨fun {p₁ p₂} k => by
      let e : objOfP b (pt (pullback φ₁ φ₂) p₁) ≅ objOfP b (pt (pullback φ₁ φ₂) p₂) := asIso k
      have he₁ : Nonempty (RX.objOf ((pullback.fst φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₁)) ≅
          RX.objOf ((pullback.fst φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₂))) := by
        obtain ⟨i₁⟩ := hobjOfP_fst b (pt (pullback φ₁ φ₂) p₁)
        obtain ⟨i₂⟩ := hobjOfP_fst b (pt (pullback φ₁ φ₂) p₂)
        refine ⟨i₁.symm ≪≫ CategoricalPullback.mkIso
          ⟨e.hom.fst, e.inv.fst, congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
            congrArg CategoricalPullback.Hom.fst e.inv_hom_id⟩
          ⟨e.hom.snd, e.inv.snd, congrArg CategoricalPullback.Hom.snd e.hom_inv_id,
            congrArg CategoricalPullback.Hom.snd e.inv_hom_id⟩
          (by exact congrArg CategoricalPullback.Hom.fst e.hom.w) ≪≫ i₂⟩
      have he₂ : Nonempty (RZ.objOf ((pullback.snd φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₁)) ≅
          RZ.objOf ((pullback.snd φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₂))) := by
        obtain ⟨i₁⟩ := hobjOfP_snd b (pt (pullback φ₁ φ₂) p₁)
        obtain ⟨i₂⟩ := hobjOfP_snd b (pt (pullback φ₁ φ₂) p₂)
        refine ⟨i₁.symm ≪≫ CategoricalPullback.mkIso
          ⟨e.hom.fst, e.inv.fst, congrArg CategoricalPullback.Hom.fst e.hom_inv_id,
            congrArg CategoricalPullback.Hom.fst e.inv_hom_id⟩
          ⟨e.hom.snd, e.inv.snd, congrArg CategoricalPullback.Hom.snd e.hom_inv_id,
            congrArg CategoricalPullback.Hom.snd e.inv_hom_id⟩
          (by exact congrArg CategoricalPullback.Hom.snd e.hom.w) ≪≫ i₂⟩
      have h1 : (pullback.fst φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₁) =
          (pullback.fst φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₂) :=
        (RX.pointOf_objOf _).symm.trans ((RX.pointOf_eq_iff.2 he₁).trans (RX.pointOf_objOf _))
      have h2 : (pullback.snd φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₁) =
          (pullback.snd φ₁ φ₂).app b (pt (pullback φ₁ φ₂) p₂) :=
        (RZ.pointOf_objOf _).symm.trans ((RZ.pointOf_eq_iff.2 he₂).trans (RZ.pointOf_objOf _))
      exact ⟨homOfEq (pullback φ₁ φ₂) (T := b.unop) (hP_ext h1 h2), (hsub b _ _).elim _ _⟩⟩
    have hess : (equivP b).EssSurj := ⟨fun c => by
      let c₁ := proj₁ b c
      let c₂ := proj₂ b c
      let x := RX.pointOf c₁
      let z := RZ.pointOf c₂
      have hx : Nonempty (RX.objOf x ≅ c₁) := RX.pointOf_eq_iff.1 (RX.pointOf_objOf x)
      have hz : Nonempty (RZ.objOf z ≅ c₂) := RZ.pointOf_eq_iff.1 (RZ.pointOf_objOf z)
      have hxz : φ₁.app b x = φ₂.app b z := by
        change RY.pointOf ((toY₁ b).obj (RX.objOf x)) = RY.pointOf ((toY₂ b).obj (RZ.objOf z))
        rw [RY.pointOf_eq_iff]
        obtain ⟨ex⟩ := hx
        obtain ⟨ez⟩ := hz
        have hmid : (toY₁ b).obj c₁ ≅ (toY₂ b).obj c₂ :=
          CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
            simp only [Iso.refl_hom]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            exact c.iso.hom.w.symm)
        exact ⟨(toY₁ b).mapIso ex ≪≫ hmid ≪≫ ((toY₂ b).mapIso ez).symm⟩
      obtain ⟨p, hp1, hp2⟩ := hP_mk x z hxz
      refine ⟨show ULift.{u + 1} (Discrete ((pullback φ₁ φ₂).obj b)) from ⟨⟨p⟩⟩, ?_⟩
      obtain ⟨i₁⟩ := hobjOfP_fst b p
      obtain ⟨i₂⟩ := hobjOfP_snd b p
      obtain ⟨ex⟩ := hx
      obtain ⟨ez⟩ := hz
      rw [hp1] at i₁
      rw [hp2] at i₂
      exact hprojIso ⟨i₁ ≪≫ ex⟩ ⟨i₂ ≪≫ ez⟩⟩
    exact { full := hfull, faithful := hfaith, essSurj := hess }
  refine ⟨{
    space := pullback φ₁ φ₂
    isAlgebraicSpace := hP
    equiv := equivP
    isEquivalence := hisEquiv
    naturality := fun {b b'} v =>
      NatIso.ofComponents (fun p =>
        let q : (pullback φ₁ φ₂).obj b := pt (pullback φ₁ φ₂) (T := b.unop) p
        let q' : (pullback φ₁ φ₂).obj b' := (pullback φ₁ φ₂).map v q
        have h1 : (pullback.fst φ₁ φ₂).app b' q' =
            RX.space.map v ((pullback.fst φ₁ φ₂).app b q) :=
          congrArg (fun (m : (pullback φ₁ φ₂).obj b ⟶ RX.space.obj b') => m q)
            ((pullback.fst φ₁ φ₂).naturality v)
        have h2 : (pullback.snd φ₁ φ₂).app b' q' =
            RZ.space.map v ((pullback.snd φ₁ φ₂).app b q) :=
          congrArg (fun (m : (pullback φ₁ φ₂).obj b ⟶ RZ.space.obj b') => m q)
            ((pullback.snd φ₁ φ₂).naturality v)
        have hproj1 : Nonempty (proj₁ b' (objOfP b' q') ≅
            proj₁ b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v).obj (objOfP b q))) := by
          obtain ⟨i₁'⟩ := hobjOfP_fst b' q'
          obtain ⟨i₁⟩ := hobjOfP_fst b q
          have eRX : RX.objOf (RX.space.map v ((pullback.fst φ₁ φ₂).app b q)) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ t₁ v).obj (RX.objOf ((pullback.fst φ₁ φ₂).app b q)) :=
            (RX.naturality v).app (show ULift.{u + 1} (Discrete (RX.space.obj b)) from
              ⟨⟨(pullback.fst φ₁ φ₂).app b q⟩⟩)
          rw [h1] at i₁'
          refine ⟨i₁' ≪≫ eRX ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ t₁ v).mapIso i₁.symm ≪≫
            CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
          simp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          symm
          have hm1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a₁ t₁ v (proj₁ b (objOfP b q))
          have hm := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a t v (objOfP b q)
          change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₁ t₁ v).obj (proj₁ b (objOfP b q))).iso.hom =
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v).obj (objOfP b q)).iso.hom).fst
          erw [hm1, hm]
          have ha1 : (a₁.naturality v.toLoc).hom.toNatTrans.app (objOfP b q).fst =
              ((a.naturality v.toLoc).hom.toNatTrans.app (objOfP b q).fst).fst :=
            (hvcomp_nat_hom a (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) v _).trans (Category.comp_id _)
          have ht1 : (t₁.naturality v.toLoc).inv.toNatTrans.app (objOfP b q).snd =
              ((t.naturality v.toLoc).inv.toNatTrans.app (objOfP b q).snd).fst :=
            (hvcomp_nat_inv t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) v _).trans (Category.id_comp _)
          erw [ha1, ht1]
          rfl
        have hproj2 : Nonempty (proj₂ b' (objOfP b' q') ≅
            proj₂ b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v).obj (objOfP b q))) := by
          obtain ⟨i₂'⟩ := hobjOfP_snd b' q'
          obtain ⟨i₂⟩ := hobjOfP_snd b q
          have eRZ : RZ.objOf (RZ.space.map v ((pullback.snd φ₁ φ₂).app b q)) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₂ t₂ v).obj (RZ.objOf ((pullback.snd φ₁ φ₂).app b q)) :=
            (RZ.naturality v).app (show ULift.{u + 1} (Discrete (RZ.space.obj b)) from
              ⟨⟨(pullback.snd φ₁ φ₂).app b q⟩⟩)
          rw [h2] at i₂'
          refine ⟨i₂' ≪≫ eRZ ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₂ t₂ v).mapIso i₂.symm ≪≫
            CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
          simp only [Iso.refl_hom]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          symm
          have hm2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a₂ t₂ v (proj₂ b (objOfP b q))
          have hm := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a t v (objOfP b q)
          change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a₂ t₂ v).obj (proj₂ b (objOfP b q))).iso.hom =
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v).obj (objOfP b q)).iso.hom).snd
          erw [hm2, hm]
          have ha2 : (a₂.naturality v.toLoc).hom.toNatTrans.app (objOfP b q).fst =
              ((a.naturality v.toLoc).hom.toNatTrans.app (objOfP b q).fst).snd :=
            (hvcomp_nat_hom a (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v _).trans (Category.comp_id _)
          have ht2 : (t₂.naturality v.toLoc).inv.toNatTrans.app (objOfP b q).snd =
              ((t.naturality v.toLoc).inv.toNatTrans.app (objOfP b q).snd).snd :=
            (hvcomp_nat_inv t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v _).trans (Category.id_comp _)
          erw [ha2, ht2]
          rfl
        (hprojIso hproj1 hproj2).some)
        (fun _ => (hsub b' _ _).elim _ _) }, trivial⟩

end HodgeAtoms.Stack
