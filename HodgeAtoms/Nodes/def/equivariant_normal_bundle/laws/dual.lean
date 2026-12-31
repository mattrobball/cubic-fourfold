module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.dual_rel
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open Opposite
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Congruence of finite locally free pullbacks along an equality of scheme
morphisms. -/
noncomputable def flfPullbackCongr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    FiniteLocallyFreeSheaf.pullback f ≅ FiniteLocallyFreeSheaf.pullback g := by
  subst h
  exact Iso.refl _

/-- The underlying module map of the finite locally free pullback congruence. -/
theorem flfPullbackCongr_hom_app_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (E : FiniteLocallyFreeSheaf Y) :
    ((flfPullbackCongr h).hom.app E).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≫
        (Scheme.Modules.pullbackCongr h).hom.app E.obj ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm := by
  subst h
  simp [flfPullbackCongr, Scheme.Modules.pullbackCongr, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the unit law between finite locally free sheaves and their
underlying modules: for `φ` an isomorphism of finite locally free pullbacks,
the unit law for `φ` in the finite locally free category is equivalent to the
unit law for the associated module isomorphism. -/
theorem flf_unit_iff_module_unit {X X' : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    {a q : X' ⟶ X} {u : X ⟶ X'} (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (φ : (FiniteLocallyFreeSheaf.pullback a).obj E ≅
      (FiniteLocallyFreeSheaf.pullback q).obj E) :
    ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E ≫
        (flfPullbackCongr hua.symm).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackComp u a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback u).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp u q).hom.app E ≫
        (flfPullbackCongr huq).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackId X).hom.app E = 𝟙 E) ↔
    ((Scheme.Modules.pullbackId X).inv.app E.obj ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app E.obj ≫
        (Scheme.Modules.pullbackComp u a).inv.app E.obj ≫
        (Scheme.Modules.pullback u).map
          ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a E)).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso φ ≪≫
            eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)).hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr huq).hom.app E.obj ≫
        (Scheme.Modules.pullbackId X).hom.app E.obj = 𝟙 E.obj) := by
  have hEq1 : ∀ {P Q : X.Modules} (p : P = Q), eqToHom p.symm ≫ eqToHom p = 𝟙 Q := by
    intro P Q p
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have hEq2 : ∀ {P Q : X.Modules} (p : P = Q), eqToHom p ≫ eqToHom p.symm = 𝟙 P := by
    intro P Q p
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have hEq1' : ∀ {P Q R : X.Modules} (p : P = Q) (f : Q ⟶ R),
      eqToHom p.symm ≫ eqToHom p ≫ f = f := by
    intro P Q R p f
    rw [← Category.assoc, hEq1 p, Category.id_comp]
  have hEq2' : ∀ {P Q R : X.Modules} (p : P = Q) (f : P ⟶ R),
      eqToHom p ≫ eqToHom p.symm ≫ f = f := by
    intro P Q R p f
    rw [← Category.assoc, hEq2 p, Category.id_comp]
  have hφm : ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a E)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso φ ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a E).symm ≫ φ.hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q E) := rfl
  constructor
  · intro h
    have hh := congrArg (fun f => f.hom) h
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.id_hom,
      FiniteLocallyFreeSheaf.pullbackId_inv_app_hom, flfPullbackCongr_hom_app_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at hh
    rw [hφm]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hh
  · intro h
    rw [hφm] at h
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.id_hom,
      FiniteLocallyFreeSheaf.pullbackId_inv_app_hom, flfPullbackCongr_hom_app_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
      FiniteLocallyFreeSheaf.pullbackId_app_hom_hom, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- Transport of the cocycle law between finite locally free sheaves and their
underlying modules. -/
theorem flf_cocycle_iff_module_cocycle {X X' X'' : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    {a q : X' ⟶ X} {m b r : X'' ⟶ X'} (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a)
    (hmq : m ≫ q = r ≫ q)
    (φ : (FiniteLocallyFreeSheaf.pullback a).obj E ≅
      (FiniteLocallyFreeSheaf.pullback q).obj E) :
    ((FiniteLocallyFreeSheaf.pullbackComp m a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback m).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp m q).hom.app E ≫
        (flfPullbackCongr hmq).hom.app E =
      (flfPullbackCongr hma).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackComp b a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback b).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp b q).hom.app E ≫
        (flfPullbackCongr hbq).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackComp r a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback r).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp r q).hom.app E) ↔
    ((Scheme.Modules.pullbackComp m a).inv.app E.obj ≫
        (Scheme.Modules.pullback m).map
          ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a E)).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso φ ≪≫
            eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)).hom ≫
        (Scheme.Modules.pullbackComp m q).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hmq).hom.app E.obj =
      (Scheme.Modules.pullbackCongr hma).hom.app E.obj ≫
        (Scheme.Modules.pullbackComp b a).inv.app E.obj ≫
        (Scheme.Modules.pullback b).map
          ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a E)).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso φ ≪≫
            eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)).hom ≫
        (Scheme.Modules.pullbackComp b q).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hbq).hom.app E.obj ≫
        (Scheme.Modules.pullbackComp r a).inv.app E.obj ≫
        (Scheme.Modules.pullback r).map
          ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a E)).symm ≪≫
            (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso φ ≪≫
            eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)).hom ≫
        (Scheme.Modules.pullbackComp r q).hom.app E.obj) := by
  have hEq1 : ∀ {P Q : X''.Modules} (p : P = Q), eqToHom p.symm ≫ eqToHom p = 𝟙 Q := by
    intro P Q p
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have hEq2 : ∀ {P Q : X''.Modules} (p : P = Q), eqToHom p ≫ eqToHom p.symm = 𝟙 P := by
    intro P Q p
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have hEq1' : ∀ {P Q R : X''.Modules} (p : P = Q) (f : Q ⟶ R),
      eqToHom p.symm ≫ eqToHom p ≫ f = f := by
    intro P Q R p f
    rw [← Category.assoc, hEq1 p, Category.id_comp]
  have hEq2' : ∀ {P Q R : X''.Modules} (p : P = Q) (f : P ⟶ R),
      eqToHom p ≫ eqToHom p.symm ≫ f = f := by
    intro P Q R p f
    rw [← Category.assoc, hEq2 p, Category.id_comp]
  have hφm : ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj a E)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree X').ι.mapIso φ ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q E)).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a E).symm ≫ φ.hom.hom ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q E) := rfl
  constructor
  · intro h
    have hh := congrArg (fun f => f.hom) h
    simp only [ObjectProperty.FullSubcategory.comp_hom, flfPullbackCongr_hom_app_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, CategoryTheory.Functor.comp_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at hh
    rw [hφm]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, CategoryTheory.Functor.comp_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    with_reducible refine (cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ a) E))).mp ?_
    with_reducible refine (cancel_mono (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (r ≫ q) E).symm)).mp ?_
    rw [Category.assoc, Category.assoc]
    exact hh
  · intro h
    rw [hφm] at h
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, CategoryTheory.Functor.comp_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, flfPullbackCongr_hom_app_hom,
      FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
      FiniteLocallyFreeSheaf.pullback_map_hom,
      FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, Category.assoc, hEq1', hEq2', FiniteLocallyFreeSheaf.pullback_obj_obj, CategoryTheory.Functor.comp_obj, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
    simpa only [Category.assoc] using congrArg (fun t => eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (m ≫ a) E) ≫ t ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (r ≫ q) E).symm) h

section Atoms

variable {X Y Z : Scheme.{u}}

/-- The comparison `f^* g^* (E^∨) ≅ (f^* g^* E)^∨`. -/
noncomputable def dualCompIso (f : X ⟶ Y) (g : Y ⟶ Z) (E : FiniteLocallyFreeSheaf Z) :
    (FiniteLocallyFreeSheaf.pullback f).obj ((FiniteLocallyFreeSheaf.pullback g).obj
        (FiniteLocallyFreeSheaf.dual E)) ≅
      FiniteLocallyFreeSheaf.dualFunctor.obj (op ((FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback g).obj E))) :=
  (FiniteLocallyFreeSheaf.pullback f).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso g E) ≪≫
    FiniteLocallyFreeSheaf.pullbackDualIso f ((FiniteLocallyFreeSheaf.pullback g).obj E)

/-- The comparison `f^* (E^∨) ≅ (f^* E)^∨`, with target written by the duality functor. -/
noncomputable def dualOneIso (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (FiniteLocallyFreeSheaf.pullback f).obj (FiniteLocallyFreeSheaf.dual E) ≅
      FiniteLocallyFreeSheaf.dualFunctor.obj (op ((FiniteLocallyFreeSheaf.pullback f).obj E)) :=
  FiniteLocallyFreeSheaf.pullbackDualIso f E

/-- `E^∨` as a value of the duality functor. -/
noncomputable def dualZeroIso (E : FiniteLocallyFreeSheaf Y) :
    FiniteLocallyFreeSheaf.dual E ≅ FiniteLocallyFreeSheaf.dualFunctor.obj (op E) :=
  Iso.refl _

/-- The inverse composition comparison of pullbacks is dual to the composition comparison. -/
theorem dualRel_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (E : FiniteLocallyFreeSheaf Z) :
    DualRel FiniteLocallyFreeSheaf.dualFunctor (dualOneIso (f ≫ g) E).hom (dualCompIso f g E).hom
      ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.app E)
      ((FiniteLocallyFreeSheaf.pullbackComp f g).inv.app (FiniteLocallyFreeSheaf.dual E)) :=
  (dualRel_iff _ _ _ _ _).mpr (FiniteLocallyFreeSheaf.pullbackDualIso_hom_comp f g E).symm

/-- The composition comparison of pullbacks is dual to its inverse. -/
theorem dualRel_comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (E : FiniteLocallyFreeSheaf Z) :
    DualRel FiniteLocallyFreeSheaf.dualFunctor (dualCompIso f g E).hom (dualOneIso (f ≫ g) E).hom
      ((FiniteLocallyFreeSheaf.pullbackComp f g).inv.app E)
      ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.app (FiniteLocallyFreeSheaf.dual E)) :=
  DualRel.symm ((FiniteLocallyFreeSheaf.pullbackComp f g).symm.app E)
    ((FiniteLocallyFreeSheaf.pullbackComp f g).symm.app (FiniteLocallyFreeSheaf.dual E))
    (dualRel_comp_inv f g E)

/-- The identity comparison of pullback is dual to its inverse. -/
theorem dualRel_id_hom (E : FiniteLocallyFreeSheaf X) :
    DualRel FiniteLocallyFreeSheaf.dualFunctor (dualOneIso (𝟙 X) E).hom (dualZeroIso E).hom
      ((FiniteLocallyFreeSheaf.pullbackId X).inv.app E)
      ((FiniteLocallyFreeSheaf.pullbackId X).hom.app (FiniteLocallyFreeSheaf.dual E)) :=
  (dualRel_iff _ _ _ _ _).mpr ((Category.comp_id ((FiniteLocallyFreeSheaf.pullbackId X).hom.app
    (FiniteLocallyFreeSheaf.dual E))).trans
      (FiniteLocallyFreeSheaf.pullbackDualIso_hom_id E).symm)

/-- The inverse identity comparison of pullback is dual to the identity comparison. -/
theorem dualRel_id_inv (E : FiniteLocallyFreeSheaf X) :
    DualRel FiniteLocallyFreeSheaf.dualFunctor (dualZeroIso E).hom (dualOneIso (𝟙 X) E).hom
      ((FiniteLocallyFreeSheaf.pullbackId X).hom.app E)
      ((FiniteLocallyFreeSheaf.pullbackId X).inv.app (FiniteLocallyFreeSheaf.dual E)) :=
  DualRel.symm ((FiniteLocallyFreeSheaf.pullbackId X).app E)
    ((FiniteLocallyFreeSheaf.pullbackId X).app (FiniteLocallyFreeSheaf.dual E)) (dualRel_id_hom E)

/-- The congruence of pullbacks is dual to its inverse. -/
theorem dualRel_congr {f g : X ⟶ Y} (h : f = g) (E : FiniteLocallyFreeSheaf Y) :
    DualRel FiniteLocallyFreeSheaf.dualFunctor (dualOneIso f E).hom (dualOneIso g E).hom
      ((flfPullbackCongr h).inv.app E)
      ((flfPullbackCongr h).hom.app (FiniteLocallyFreeSheaf.dual E)) := by
  subst h
  exact DualRel.refl _ _

/-- The pullback of the dual isomorphism is dual to the pullback of the inverse. -/
theorem dualRel_map (u : X ⟶ Y) {a q : Y ⟶ Z} (E : FiniteLocallyFreeSheaf Z)
    (φ : (FiniteLocallyFreeSheaf.pullback a).obj E ≅ (FiniteLocallyFreeSheaf.pullback q).obj E) :
    DualRel FiniteLocallyFreeSheaf.dualFunctor (dualCompIso u a E).hom (dualCompIso u q E).hom
      ((FiniteLocallyFreeSheaf.pullback u).map φ.inv)
      ((FiniteLocallyFreeSheaf.pullback u).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso a E) ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso φ.symm.op ≪≫
            (FiniteLocallyFreeSheaf.pullbackDualIso q E).symm).hom) := by
  have h1 : ((FiniteLocallyFreeSheaf.pullbackDualIso a E) ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso φ.symm.op ≪≫
            (FiniteLocallyFreeSheaf.pullbackDualIso q E).symm).hom ≫
        (FiniteLocallyFreeSheaf.pullbackDualIso q E).hom =
      (FiniteLocallyFreeSheaf.pullbackDualIso a E).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map φ.inv.op :=
    ((Iso.comp_inv_eq (FiniteLocallyFreeSheaf.pullbackDualIso q E)).mp (Category.assoc _ _ _)).symm
  have h2 := (Functor.map_comp (FiniteLocallyFreeSheaf.pullback u) _ _).symm.trans
    ((congrArg (FiniteLocallyFreeSheaf.pullback u).map h1).trans
      (Functor.map_comp (FiniteLocallyFreeSheaf.pullback u) _ _))
  refine (dualRel_iff _ _ _ _ _).mpr ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (FiniteLocallyFreeSheaf.pullbackDualIso u
    ((FiniteLocallyFreeSheaf.pullback q).obj E)).hom) h2).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg ((FiniteLocallyFreeSheaf.pullback u).map
    (FiniteLocallyFreeSheaf.pullbackDualIso a E).hom ≫ ·)
      (FiniteLocallyFreeSheaf.pullbackDualIso_naturality u φ.inv)).trans (Category.assoc _ _ _).symm

end Atoms

/-- Dual transport of the unit law: if an isomorphism `φ` of finite locally
free pullbacks satisfies the unit law, so does its dual pullback isomorphism. -/
theorem dual_flf_unit {X X' : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    {a q : X' ⟶ X} {u : X ⟶ X'} (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (φ : (FiniteLocallyFreeSheaf.pullback a).obj E ≅
      (FiniteLocallyFreeSheaf.pullback q).obj E)
    (hφ : (FiniteLocallyFreeSheaf.pullbackId X).inv.app E ≫
        (flfPullbackCongr hua.symm).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackComp u a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback u).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp u q).hom.app E ≫
        (flfPullbackCongr huq).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackId X).hom.app E = 𝟙 E) :
    NatTrans.app (FiniteLocallyFreeSheaf.pullbackId X).inv (FiniteLocallyFreeSheaf.dual E) ≫
        (flfPullbackCongr hua.symm).hom.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullbackComp u a).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullback u).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso a E) ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso φ.symm.op ≪≫
            (FiniteLocallyFreeSheaf.pullbackDualIso q E).symm).hom ≫
        NatTrans.app (FiniteLocallyFreeSheaf.pullbackComp u q).hom (FiniteLocallyFreeSheaf.dual E) ≫
        NatTrans.app (flfPullbackCongr huq).hom (FiniteLocallyFreeSheaf.dual E) ≫
        NatTrans.app (FiniteLocallyFreeSheaf.pullbackId X).hom (FiniteLocallyFreeSheaf.dual E) =
      𝟙 (FiniteLocallyFreeSheaf.dual E) := by
  exact DualRel.eq_of_eq
    (e₁ := (FiniteLocallyFreeSheaf.pullbackId X).symm.app E ≪≫
      (flfPullbackCongr hua.symm).app E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp u a).symm.app E ≪≫
      (FiniteLocallyFreeSheaf.pullback u).mapIso φ ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp u q).app E ≪≫
      (flfPullbackCongr huq).app E ≪≫ (FiniteLocallyFreeSheaf.pullbackId X).app E)
    (e₂ := Iso.refl E) (dA := (dualZeroIso E).hom) (dB := (dualZeroIso E).hom) hφ
    ((dualRel_id_inv E).comp ((dualRel_congr hua.symm E).comp ((dualRel_comp_inv u a E).comp
      ((dualRel_map u E φ).comp ((dualRel_comp_hom u q E).comp
        ((dualRel_congr huq E).comp (dualRel_id_hom E)))))))
    (DualRel.refl _ _)

/-- Dual transport of the cocycle law: if an isomorphism `φ` of finite locally
free pullbacks satisfies the cocycle law, so does its dual pullback isomorphism. -/
theorem dual_flf_cocycle {X X' X'' : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
    {a q : X' ⟶ X} {m b r : X'' ⟶ X'} (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a)
    (hmq : m ≫ q = r ≫ q)
    (φ : (FiniteLocallyFreeSheaf.pullback a).obj E ≅
      (FiniteLocallyFreeSheaf.pullback q).obj E)
    (hφ : (FiniteLocallyFreeSheaf.pullbackComp m a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback m).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp m q).hom.app E ≫
        (flfPullbackCongr hmq).hom.app E =
      (flfPullbackCongr hma).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackComp b a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback b).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp b q).hom.app E ≫
        (flfPullbackCongr hbq).hom.app E ≫
        (FiniteLocallyFreeSheaf.pullbackComp r a).inv.app E ≫
        (FiniteLocallyFreeSheaf.pullback r).map φ.hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp r q).hom.app E) :
    (FiniteLocallyFreeSheaf.pullbackComp m a).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullback m).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso a E) ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso φ.symm.op ≪≫
            (FiniteLocallyFreeSheaf.pullbackDualIso q E).symm).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp m q).hom.app (FiniteLocallyFreeSheaf.dual E) ≫
        (flfPullbackCongr hmq).hom.app (FiniteLocallyFreeSheaf.dual E) =
      (flfPullbackCongr hma).hom.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullbackComp b a).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullback b).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso a E) ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso φ.symm.op ≪≫
            (FiniteLocallyFreeSheaf.pullbackDualIso q E).symm).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp b q).hom.app (FiniteLocallyFreeSheaf.dual E) ≫
        (flfPullbackCongr hbq).hom.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullbackComp r a).inv.app (FiniteLocallyFreeSheaf.dual E) ≫
        (FiniteLocallyFreeSheaf.pullback r).map
          ((FiniteLocallyFreeSheaf.pullbackDualIso a E) ≪≫
            FiniteLocallyFreeSheaf.dualFunctor.mapIso φ.symm.op ≪≫
            (FiniteLocallyFreeSheaf.pullbackDualIso q E).symm).hom ≫
        (FiniteLocallyFreeSheaf.pullbackComp r q).hom.app (FiniteLocallyFreeSheaf.dual E) := by
  exact DualRel.eq_of_eq
    (e₁ := (FiniteLocallyFreeSheaf.pullbackComp m a).symm.app E ≪≫
      (FiniteLocallyFreeSheaf.pullback m).mapIso φ ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp m q).app E ≪≫ (flfPullbackCongr hmq).app E)
    (e₂ := (flfPullbackCongr hma).app E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp b a).symm.app E ≪≫
      (FiniteLocallyFreeSheaf.pullback b).mapIso φ ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp b q).app E ≪≫ (flfPullbackCongr hbq).app E ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp r a).symm.app E ≪≫
      (FiniteLocallyFreeSheaf.pullback r).mapIso φ ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp r q).app E)
    (dA := (dualOneIso (m ≫ a) E).hom) (dB := (dualOneIso (r ≫ q) E).hom) hφ
    ((dualRel_comp_inv m a E).comp ((dualRel_map m E φ).comp ((dualRel_comp_hom m q E).comp
      (dualRel_congr hmq E))))
    ((dualRel_congr hma E).comp ((dualRel_comp_inv b a E).comp ((dualRel_map b E φ).comp
      ((dualRel_comp_hom b q E).comp ((dualRel_congr hbq E).comp ((dualRel_comp_inv r a E).comp
        ((dualRel_map r E φ).comp (dualRel_comp_hom r q E))))))))

end HodgeAtoms
