module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.Groupoids.DescentIso
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms


open Scheme.Modules Stacks.Groupoids

/-- The Cartesian transition on the underlying sheaves. -/
abbrev contact_orbit_iso {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) :
    (pullback k.base).obj (B.pullback y).obj ≅ (B.pullback x).obj :=
  eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)).symm ≪≫
    (ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans B k)

/-- Composition at the level of underlying modules. -/
theorem contact_orbit_comp {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (m : y ⟶ z) :
    (contact_orbit_iso B (k ≫ m)).hom =
      (pullbackComp k.base m.base).inv.app (B.pullback z).obj ≫
        (pullback k.base).map (contact_orbit_iso B m).hom ≫ (contact_orbit_iso B k).hom := by
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (k ≫ m).base (B.pullback z)).symm ≫
        (stackFiniteLocallyFree_trans B (k ≫ m)).hom.hom =
      (pullbackComp k.base m.base).inv.app (B.pullback z).obj ≫
        (pullback k.base).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj m.base (B.pullback z)).symm ≫
            (stackFiniteLocallyFree_trans B m).hom.hom) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans B k).hom.hom
  have hc := stackFiniteLocallyFree_trans_comp B k m
  have hobj := congrArg (fun i => i.hom.hom) hc
  simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullback_map_hom] at hobj
  have hpc : ((FiniteLocallyFreeSheaf.pullbackComp k.base m.base).symm.app (B.pullback z)).hom.hom =
      ((FiniteLocallyFreeSheaf.pullbackComp k.base m.base).inv.app (B.pullback z)).hom := rfl
  rw [hpc, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom] at hobj
  rw [hobj]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]


/-- A mark preserved along the first leg computes the entire pullback of a
chart isomorphism along a composite. -/
theorem contact_orbit_path {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (m : y ⟶ z)
    {X : Scheme.{0}} (M : X.Modules) (f : y.base ⟶ X) (u : x.base ⟶ X)
    (e : (B.pullback y).obj ≅ (pullback f).obj M)
    (i : (B.pullback x).obj ≅ (pullback u).obj M) (h : k.base ≫ f = u)
    (hi : (stackFiniteLocallyFree_trans B k).hom.hom ≫ i.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
      (pullback k.base).map e.hom ≫ (pullbackComp k.base f).hom.app M ≫
        (pullbackCongr h).hom.app M) :
    (pullback k.base).map ((contact_orbit_iso B m).hom ≫ e.hom) ≫
      (pullbackComp k.base f).hom.app M =
    (pullbackComp k.base m.base).hom.app (B.pullback z).obj ≫
      (contact_orbit_iso B (k ≫ m)).hom ≫ i.hom ≫ (pullbackCongr h.symm).hom.app M := by
  have hj : (contact_orbit_iso B k).hom ≫ i.hom =
      (pullback k.base).map e.hom ≫ (pullbackComp k.base f).hom.app M ≫
        (pullbackCongr h).hom.app M := by
    change (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)).symm ≫ (stackFiniteLocallyFree_trans B k).hom.hom) ≫ _ = _
    rw [Category.assoc, hi, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [contact_orbit_comp B k m, Category.assoc ((pullbackComp k.base m.base).inv.app _), Iso.hom_inv_id_app_assoc, Functor.map_comp]
  simp only [Category.assoc, reassoc_of% hj, pullbackCongr_hom_app_comp,
    pullbackCongr_hom_app_self, Category.comp_id]

/-- Compute a chart along two representatives with a common composite. -/
theorem contact_orbit_transition {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k l : x ⟶ y) (m : y ⟶ z)
    (h : l ≫ m = k ≫ m)
    {X : Scheme.{0}} (M : X.Modules) (f : y.base ⟶ X) (u v : x.base ⟶ X)
    (e : (B.pullback y).obj ≅ (pullback f).obj M)
    (i : (B.pullback x).obj ≅ (pullback u).obj M)
    (j : (B.pullback x).obj ≅ (pullback v).obj M)
    (hu : k.base ≫ f = u) (hv : l.base ≫ f = v)
    (hi : (stackFiniteLocallyFree_trans B k).hom.hom ≫ i.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj k.base (B.pullback y)) ≫
      (pullback k.base).map e.hom ≫ (pullbackComp k.base f).hom.app M ≫
        (pullbackCongr hu).hom.app M)
    (hj : (stackFiniteLocallyFree_trans B l).hom.hom ≫ j.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj l.base (B.pullback y)) ≫
      (pullback l.base).map e.hom ≫ (pullbackComp l.base f).hom.app M ≫
        (pullbackCongr hv).hom.app M)
    (φ : (pullback (l.base ≫ f)).obj M ⟶ (pullback (k.base ≫ f)).obj M)
    (hφ : j.hom ≫ (pullbackCongr hv.symm).hom.app M ≫ φ =
      i.hom ≫ (pullbackCongr hu.symm).hom.app M) :
    let E := contact_orbit_iso B m ≪≫ e
    (pullback l.base).map E.hom ≫ (pullbackComp l.base f).hom.app M ≫ φ =
      (pullbackComp l.base m.base).hom.app (B.pullback z).obj ≫
      (pullbackCongr (show l.base ≫ m.base = k.base ≫ m.base from
        congrArg (fun a : x ⟶ z => a.base) h)).hom.app (B.pullback z).obj ≫
      (pullbackComp k.base m.base).inv.app (B.pullback z).obj ≫
      (pullback k.base).map E.hom ≫ (pullbackComp k.base f).hom.app M := by
  have he : ∀ (b c : x ⟶ z) (w : b = c), (contact_orbit_iso B b).hom =
      (pullbackCongr (show b.base = c.base from congrArg (fun a : x ⟶ z => a.base) w)).hom.app (B.pullback z).obj ≫
      (contact_orbit_iso B c).hom := by
    rintro b _ rfl
    rw [pullbackCongr_hom_app_self, Category.id_comp]
  intro E
  have hE : E.hom = (contact_orbit_iso B m).hom ≫ e.hom := rfl
  rw [hE]
  rw [← Category.assoc, contact_orbit_path B l m M f v e j hv hj,
    contact_orbit_path B k m M f u e i hu hi, Iso.inv_hom_id_app_assoc, he _ _ h]
  simp only [Category.assoc, hφ]

end HodgeAtoms
