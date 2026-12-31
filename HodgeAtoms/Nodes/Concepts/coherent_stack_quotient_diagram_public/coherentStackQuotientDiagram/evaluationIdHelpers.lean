module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Category.Cat
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

namespace Stack

universe u v w

/-- Equality of morphisms of a Grothendieck construction from equal bases and a heterogeneous
equality of fibres. -/
theorem grothHom_ext {C : Type u} [Category C] {F : LocallyDiscrete C ⥤ᵖ Cat.{v, w}}
    {a b : F.Grothendieck} {f g : a ⟶ b}
    (hbase : f.base = g.base) (hfiber : HEq f.fiber g.fiber) : f = g := by
  cases f with | mk fb ff =>
  cases g with | mk gb gf =>
  dsimp only at hbase hfiber
  subst hbase
  congr 1
  exact eq_of_heq hfiber

/-- A category-theoretic inverse using an explicit `IsGroupoid` instance. -/
noncomputable abbrev groupoidInv {C : Type u} [Category C] (h : IsGroupoid C)
    {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  @inv C _ X Y f (h.all_isIso f)

theorem groupoidInv_hom_inv_id {C : Type u} [Category C] (h : IsGroupoid C)
    {X Y : C} (f : X ⟶ Y) : f ≫ groupoidInv h f = 𝟙 X :=
  @IsIso.hom_inv_id C _ X Y f (h.all_isIso f)

theorem groupoidInv_inv_hom_id {C : Type u} [Category C] (h : IsGroupoid C)
    {X Y : C} (f : X ⟶ Y) : groupoidInv h f ≫ f = 𝟙 Y :=
  @IsIso.inv_hom_id C _ X Y f (h.all_isIso f)

theorem groupoidInv_comp {C : Type u} [Category C] (h : IsGroupoid C)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    groupoidInv h (f ≫ g) = groupoidInv h g ≫ groupoidInv h f := by
  refine @IsIso.inv_eq_of_hom_inv_id C _ X Z (f ≫ g) (h.all_isIso (f ≫ g))
    (groupoidInv h g ≫ groupoidInv h f) ?_
  calc
    (f ≫ g) ≫ (groupoidInv h g ≫ groupoidInv h f)
        = f ≫ (g ≫ groupoidInv h g) ≫ groupoidInv h f := by
          rw [Category.assoc f g (groupoidInv h g ≫ groupoidInv h f),
            Category.assoc g (groupoidInv h g) (groupoidInv h f)]
    _ = f ≫ 𝟙 Y ≫ groupoidInv h f := by rw [groupoidInv_hom_inv_id h g]
    _ = 𝟙 X := by rw [Category.id_comp, groupoidInv_hom_inv_id h f]

theorem groupoidInv_map {C : Type u} [Category C] {D : Type v} [Category D]
    (hC : IsGroupoid C) (hD : IsGroupoid D) (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    F.map (groupoidInv hC f) = groupoidInv hD (F.map f) := by
  refine (@IsIso.inv_eq_of_hom_inv_id D _ _ _ (F.map f) (hD.all_isIso (F.map f))
    (F.map (groupoidInv hC f)) ?_).symm
  rw [← F.map_comp, groupoidInv_hom_inv_id hC f, F.map_id]

theorem groupoidInv_catHom {X Y : Cat} (h : IsGroupoid Y) {F G : X ⟶ Y}
    (σ : F ≅ G) (x : X) :
    groupoidInv h (σ.hom.toNatTrans.app x) = σ.inv.toNatTrans.app x :=
  @IsIso.inv_eq_of_hom_inv_id Y _ _ _ (σ.hom.toNatTrans.app x)
    (h.all_isIso (σ.hom.toNatTrans.app x)) (σ.inv.toNatTrans.app x)
    (Cat.Hom.hom_inv_id_toNatTrans_app σ x)

/-- The inverse of a component of a natural isomorphism in the bicategory of categories is the
component of the inverse natural isomorphism. -/
theorem catHom_inv_toNatTrans_app {C D : Cat} {F G : C ⟶ D} (σ : F ≅ G) (x : C) :
    inv (σ.hom.toNatTrans.app x) = σ.inv.toNatTrans.app x :=
  IsIso.inv_eq_of_hom_inv_id (Cat.Hom.hom_inv_id_toNatTrans_app σ x)

/-- The component at `x` of the natural isomorphism induced by an equality of functors is the
equality transport on the component objects. -/
theorem eqToIso_hom_app_eqToHom {C : Type u} [Category C] {D : Type v} [Category D]
    {F G : C ⥤ D} (h : F = G) (x : C) :
    (eqToIso h).hom.app x =
      eqToHom (congrArg (fun K : C ⥤ D => K.obj x) h) := by
  cases h
  rfl

/-- If a morphism is equal to another followed by an equality transport, they are
heterogeneously equal. -/
theorem heq_of_eq_comp_eqToHom {C : Type u} [Category C] {X Y Z : C}
    {f : X ⟶ Y} {g : X ⟶ Z} (e : Z = Y) (h : f = g ≫ eqToHom e) : HEq f g := by
  cases e
  exact heq_of_eq (by simpa only [eqToHom_refl, Category.comp_id] using h)

/-- A heterogeneous equality of parallel arrows is an equality followed by an equality
transport. -/
theorem eq_comp_eqToHom_of_heq {C : Type u} [Category C] {X Y Y' : C}
    {f : X ⟶ Y} {g : X ⟶ Y'} (h : HEq f g) (e : Y' = Y) :
    f = g ≫ eqToHom e := by
  cases e
  have h1 : f = g := eq_of_heq h
  simpa only [eqToHom_refl, Category.comp_id] using h1

/-- Reassociating a three-factor composite identity. -/
theorem chain_three_comp {C : Type u} [Category C]
    {X0 X1 X2 X1' X2' : C}
    {a : X0 ⟶ X1} {b : X1 ⟶ X2}
    {a' : X0 ⟶ X1'} {b' : X1' ⟶ X2'}
    {H : X1 ⟶ X1'} {G : X2 ⟶ X2'}
    (hA : a ≫ H = a') (hB : b ≫ G = H ≫ b') :
    a ≫ b ≫ G = a' ≫ b' := by
  calc
    a ≫ b ≫ G = a ≫ (H ≫ b') := by rw [hB]
    _ = (a ≫ H) ≫ b' := by rw [Category.assoc a H b']
    _ = a' ≫ b' := by rw [hA]

/-- Reassociating a four-factor composite identity into two factors. -/
theorem chain_four_comp {C : Type u} [Category C]
    {X0 X1 X2 X3 X3' X2' : C}
    {R : X0 ⟶ X1} {A : X1 ⟶ X2} {B : X2 ⟶ X3} {C1 : X3 ⟶ X3'}
    {D : X2 ⟶ X2'} {B' : X2' ⟶ X3'} {A' : X0 ⟶ X2'}
    (hB : B ≫ C1 = D ≫ B') (hA : R ≫ (A ≫ D) = A') :
    R ≫ A ≫ B ≫ C1 = A' ≫ B' := by
  calc
    R ≫ A ≫ B ≫ C1 = R ≫ A ≫ (D ≫ B') := by rw [hB]
    _ = R ≫ (A ≫ D) ≫ B' := by rw [Category.assoc A D B']
    _ = (R ≫ (A ≫ D)) ≫ B' := by rw [Category.assoc R (A ≫ D) B']
    _ = A' ≫ B' := by rw [hA]

end Stack

end HodgeAtoms

end
