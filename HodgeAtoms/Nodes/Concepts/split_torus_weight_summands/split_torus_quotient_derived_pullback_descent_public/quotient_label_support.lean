module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.cells
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Combinatorics.Quiver.Basic

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z

set_option backward.isDefEq.respectTransparency false

/-- Two morphisms in a CoGrothendieck category with equal base and heterogeneous-equal
fibers are equal. -/
theorem coGrothendieck_hom_ext {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {a b : Pseudofunctor.CoGrothendieck F}
    {f g : a ⟶ b} (hb : f.base = g.base) (hf : HEq f.fiber g.fiber) : f = g := by
  obtain ⟨f0, f1⟩ := f
  obtain ⟨g0, g1⟩ := g
  simp only at hb hf
  subst hb
  rw [eq_of_heq hf]

/-- An endomorphism of an object of `Over S` that lifts the identity of the underlying scheme
is the identity. -/
theorem over_hom_eq_id_of_isHomLift {S : Scheme.{u}} {V : Scheme.{u}} {a : Over S}
    (f : a ⟶ a) (hf : (Over.forget S).IsHomLift (𝟙 V) f) : f = 𝟙 a := by
  apply Over.OverMorphism.ext
  change (Over.forget S).map f = 𝟙 a.left
  have hfac := IsHomLift.fac' (Over.forget S) (𝟙 V) f
  have hdc : IsHomLift.codomain_eq (Over.forget S) (𝟙 V) f =
      IsHomLift.domain_eq (Over.forget S) (𝟙 V) f := Subsingleton.elim _ _
  rw [hfac, hdc]
  simp

/-- An equality endomorphism of an object is the identity. -/
theorem eqToHom_self_eq_id {C : Type u} [Category.{v} C] {A : C} (h : A = A) :
    eqToHom h = 𝟙 A := by
  rw [Subsingleton.elim h rfl]
  simp

/-- The base of an endomorphism in the strict fibre over `V` of `totalProj F` is the identity. -/
theorem fiber_hom_base_eq_id {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {V : Scheme.{u}} {a : (totalProj F).Fiber V} (f : a ⟶ a) :
    f.val.base = 𝟙 a.val.base := by
  exact over_hom_eq_id_of_isHomLift f.val.base (totalProj_vertical_base f.val f.property)

/-- The component of the coerced associator 2-cell `σ` from an equality `d ≫ p = q0`. -/
theorem sigma_component_eqToHom {W X Z P : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (q0 : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : d ≫ p = q0)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.toSchPseudofunctor.obj V) :
    let e : ((q0 ≫ q).app V).toFunctor.obj w =
        ((d ≫ (p ≫ q)).app V).toFunctor.obj w :=
      congrArg (fun k : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
        ((k ≫ q).app V).toFunctor.obj w) h.symm
    ((eqToIso (congrArg (fun k => k ≫ q) h.symm) ≪≫
      Bicategory.associator d p q).hom.as.app V).toNatTrans.app w = eqToHom e := by
  intro e
  simp only [Iso.trans_hom, CategoryTheory.eqToIso.hom,
    CategoryTheory.Pseudofunctor.StrongTrans.eqToHom_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    CategoryTheory.Pseudofunctor.StrongTrans.associator_hom_as_app,
    CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.eqToHom_app,
    CategoryTheory.Cat.associator_hom_app, CategoryTheory.eqToHom_trans]

/-- The inverse component of the same 2-cell is the inverse equality transport. -/
theorem sigma_inv_component_eqToHom {W X Z P : StackInGroupoids.{u}}
    (p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (q0 : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : d ≫ p = q0)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : W.toSchPseudofunctor.obj V) :
    let e : ((q0 ≫ q).app V).toFunctor.obj w =
        ((d ≫ (p ≫ q)).app V).toFunctor.obj w :=
      congrArg (fun k : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
        ((k ≫ q).app V).toFunctor.obj w) h.symm
    ((eqToIso (congrArg (fun k => k ≫ q) h.symm) ≪≫
      Bicategory.associator d p q).inv.as.app V).toNatTrans.app w = eqToHom e.symm := by
  intro e
  let σ : (q0 ≫ q) ≅ (d ≫ (p ≫ q)) :=
    eqToIso (congrArg (fun k => k ≫ q) h.symm) ≪≫ Bicategory.associator d p q
  let inv : ((d ≫ (p ≫ q)).app V).toFunctor.obj w ⟶
      ((q0 ≫ q).app V).toFunctor.obj w :=
    (σ.inv.as.app V).toNatTrans.app w
  have hhom : (σ.hom.as.app V).toNatTrans.app w = eqToHom e :=
    sigma_component_eqToHom p q d q0 h V w
  have hcomp : (σ.hom.as.app V).toNatTrans.app w ≫ inv = 𝟙 _ := by
    have hc := congrArg (fun m : (q0 ≫ q) ⟶ (q0 ≫ q) =>
      ((m.as.app V).toNatTrans.app w)) σ.hom_inv_id
    simpa only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.homCategory_id_as_app,
      CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] using hc
  rw [hhom] at hcomp
  have hcancel : eqToHom e.symm ≫ eqToHom e = 𝟙 _ := by
    rw [CategoryTheory.eqToHom_trans]
    rw [show e.symm.trans e = rfl from Subsingleton.elim _ _]
    simp
  change inv = eqToHom e.symm
  calc inv = 𝟙 _ ≫ inv := (Category.id_comp inv).symm
    _ = (eqToHom e.symm ≫ eqToHom e) ≫ inv := by rw [hcancel]
    _ = eqToHom e.symm ≫ (eqToHom e ≫ inv) := Category.assoc _ _ _
    _ = eqToHom e.symm ≫ 𝟙 _ := by rw [hcomp]
    _ = eqToHom e.symm := Category.comp_id _

/-- The component of a left-whiskered 2-isomorphism. -/
theorem whiskerLeftIso_component {W P Z : StackInGroupoids.{u}}
    (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    {f g : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (σ : f ≅ g) (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (w : W.toSchPseudofunctor.obj V) :
    ((Bicategory.whiskerLeftIso d σ).hom.as.app V).toNatTrans.app w =
      (σ.hom.as.app V).toNatTrans.app ((d.app V).toFunctor.obj w) := by
  rw [Bicategory.whiskerLeftIso_hom]
  change ((Bicategory.whiskerLeft d σ.hom).as.app V).toNatTrans.app w = _
  rw [Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  exact Cat.whiskerLeft_app (d.app V) (σ.hom.as.app V) w

/-- Transporting a conjugated endomorphism along an equality of objects. -/
theorem conj_rho_transport {A B : Type*} [Category A] [Category B]
    (F1 F2 : A ⥤ B) (ρ : F1 ≅ F2) {z z0 : A} (hz : z = z0)
    (m : F1.obj z ⟶ F1.obj z) :
    ρ.inv.app z0 ≫
        (eqToHom (congrArg (fun x => F1.obj x) hz).symm ≫ m ≫
          eqToHom (congrArg (fun x => F1.obj x) hz)) ≫
        ρ.hom.app z0 =
      eqToHom (congrArg (fun x => F2.obj x) hz).symm ≫
        (ρ.inv.app z ≫ m ≫ ρ.hom.app z) ≫
        eqToHom (congrArg (fun x => F2.obj x) hz) := by
  cases hz
  simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Conjugating a morphism by a loop equality of CoGrothendieck objects does not change its
fiber up to heterogeneous equality. -/
theorem coGrothendieck_fiber_conj_self {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : Pseudofunctor.CoGrothendieck F} (h : A = A) (f : A ⟶ A) :
    HEq (eqToHom h.symm ≫ f ≫ eqToHom h).fiber f.fiber := by
  rw [eqToHom_self_eq_id h]
  have h' : (𝟙 A ≫ f ≫ 𝟙 A : A ⟶ A) = f := by simp
  rw [h']

/-- Conjugating a morphism by an equality of CoGrothendieck objects does not change its
fiber up to heterogeneous equality. -/
theorem coGrothendieck_fiber_conj_heq {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A B : Pseudofunctor.CoGrothendieck F} (h : A = B) (f : A ⟶ A) :
    HEq (eqToHom h.symm ≫ f ≫ eqToHom h).fiber f.fiber := by
  cases h
  exact coGrothendieck_fiber_conj_self _ f

/-- Conjugating an endomorphism in a fiber by a loop equality of objects does not change the
fiber of its image under the Grothendieck inclusion. -/
theorem iota_map_conj_self {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {U : C}
    {a : F.obj ⟨op U⟩} (h : a = a) (L : a ⟶ a) :
    HEq ((Pseudofunctor.CoGrothendieck.ι F U).map L).fiber
      ((Pseudofunctor.CoGrothendieck.ι F U).map
        (eqToHom h ≫ L ≫ eqToHom h.symm)).fiber := by
  rw [eqToHom_self_eq_id h]
  have h' : (𝟙 a ≫ L ≫ 𝟙 a : a ⟶ a) = L := by simp
  rw [h']

/-- Conjugating an endomorphism in a fiber by an equality of objects does not change the
fiber of its image under the Grothendieck inclusion. -/
theorem iota_map_conj_heq {C : Type u} [Category.{v} C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} {U : C}
    {a b : F.obj ⟨op U⟩} (h : a = b) (L : b ⟶ b) :
    HEq ((Pseudofunctor.CoGrothendieck.ι F U).map L).fiber
      ((Pseudofunctor.CoGrothendieck.ι F U).map
        (eqToHom h ≫ L ≫ eqToHom h.symm)).fiber := by
  cases h
  exact iota_map_conj_self _ L

/-- Components of a natural transformation at equal objects are heterogeneously equal. -/
theorem natTrans_app_heq_of_eq {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {a b : C} (h : a = b) :
    HEq (α.app a) (α.app b) := by
  cases h
  exact HEq.rfl

/-- If the conjugate of an endomorphism by an isomorphism of functors on a CoGrothendieck
category is the identity on its fiber, then the endomorphism is the identity. -/
theorem coGrothendieck_hom_eq_id_of_fiber_conj {C : Type u} [Category.{v} C]
    {Q X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {F1 F2 : Pseudofunctor.CoGrothendieck X ⥤ Pseudofunctor.CoGrothendieck Q}
    (ρ : F1 ≅ F2) {z : Pseudofunctor.CoGrothendieck X}
    {m : F1.obj z ⟶ F1.obj z}
    (hbase : m.base = 𝟙 (F1.obj z).base)
    (hfib : HEq (ρ.inv.app z ≫ m ≫ ρ.hom.app z).fiber
      ((𝟙 (F2.obj z) : F2.obj z ⟶ F2.obj z).fiber)) :
    m = 𝟙 (F1.obj z) := by
  have hconj : ρ.inv.app z ≫ m ≫ ρ.hom.app z = 𝟙 (F2.obj z) := by
    apply coGrothendieck_hom_ext
    · calc
        (ρ.inv.app z ≫ m ≫ ρ.hom.app z).base
            = (ρ.inv.app z).base ≫ m.base ≫ (ρ.hom.app z).base := by
                simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
        _ = (ρ.inv.app z).base ≫ (𝟙 (F1.obj z).base) ≫ (ρ.hom.app z).base := by
                rw [hbase]
        _ = (ρ.inv.app z).base ≫ (ρ.hom.app z).base := by
                rw [Category.id_comp]
        _ = ((𝟙 (F2.obj z) : F2.obj z ⟶ F2.obj z)).base := by
                have hinv := congrArg (fun k : F2.obj z ⟶ F2.obj z => k.base)
                  (Iso.inv_hom_id_app ρ z)
                simpa only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
                  Pseudofunctor.CoGrothendieck.categoryStruct_id_base] using hinv
    · exact hfib
  have h := congrArg (fun k : F2.obj z ⟶ F2.obj z => ρ.hom.app z ≫ k ≫ ρ.inv.app z) hconj
  have hleft : ρ.hom.app z ≫ (ρ.inv.app z ≫ m ≫ ρ.hom.app z) ≫ ρ.inv.app z = m := by
    calc ρ.hom.app z ≫ (ρ.inv.app z ≫ m ≫ ρ.hom.app z) ≫ ρ.inv.app z
        = (ρ.hom.app z ≫ ρ.inv.app z) ≫ m ≫ (ρ.hom.app z ≫ ρ.inv.app z) := by
          simp only [Category.assoc]
      _ = 𝟙 (F1.obj z) ≫ m ≫ 𝟙 (F1.obj z) := by
          rw [Iso.hom_inv_id_app ρ z]
      _ = m := by simp
  have hright : ρ.hom.app z ≫ (𝟙 (F2.obj z) : F2.obj z ⟶ F2.obj z) ≫ ρ.inv.app z =
      𝟙 (F1.obj z) := by
    rw [Category.id_comp]
    exact Iso.hom_inv_id_app ρ z
  calc m = ρ.hom.app z ≫ (ρ.inv.app z ≫ m ≫ ρ.hom.app z) ≫ ρ.inv.app z := hleft.symm
    _ = ρ.hom.app z ≫ (𝟙 (F2.obj z) : F2.obj z ⟶ F2.obj z) ≫ ρ.inv.app z := h
    _ = 𝟙 (F1.obj z) := hright

/-- If the fiber of a morphism and the fiber of the identity coincide after comparison with the
identity comparison at an equal object, then the fiber of the morphism is the fiber of the
identity. -/
theorem coGrothendieck_fiber_heq_id_of_heq_mapId {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {A : Pseudofunctor.CoGrothendieck Q} {b : Q.obj ⟨op A.base⟩}
    (h : A.fiber = b) (f : A ⟶ A)
    (hf : HEq f.fiber ((Q.mapId ⟨op A.base⟩).inv.toNatTrans.app b)) :
    HEq f.fiber ((𝟙 A : A ⟶ A)).fiber := by
  have hα : HEq ((Q.mapId ⟨op A.base⟩).inv.toNatTrans.app b)
      ((Q.mapId ⟨op A.base⟩).inv.toNatTrans.app A.fiber) :=
    (natTrans_app_heq_of_eq (Q.mapId ⟨op A.base⟩).inv.toNatTrans h).symm
  have hid : ((𝟙 A : A ⟶ A)).fiber =
      (Q.mapId ⟨op A.base⟩).inv.toNatTrans.app A.fiber :=
    Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber A
  exact HEq.trans (HEq.trans hf hα) (heq_of_eq hid).symm

/-- Transporting a heterogeneous equality against a natural transformation component along an
equality of objects. -/
theorem heq_of_heq_natTrans_app {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {a b : C} (h : a = b)
    {A : Type _} {x : A} (H : HEq x (α.app b)) : HEq x (α.app a) := by
  cases h
  exact H

/-- Transporting a heterogeneous equality to a natural transformation component, when the
right-hand term is only equal to that component. -/
theorem heq_of_heq_eq_natTrans_app {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (α : F ⟶ G) {a b : C} (h : a = b)
    {A : Type _} {x : A} {y : F.obj b ⟶ G.obj b}
    (hy : y = α.app b) (H : HEq x y) : HEq x (α.app a) := by
  cases h
  rw [← hy]
  exact H

end HodgeAtoms.Stack
