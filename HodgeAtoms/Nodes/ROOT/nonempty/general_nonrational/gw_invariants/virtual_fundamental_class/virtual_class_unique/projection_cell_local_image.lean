module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

theorem projection_cell_local_image
    {M : StackOver (Spec (.of ℂ))} {U B : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M.X)
    (p p' : St M.X ⟶ St B)
    (δ : (π ≫ p : St U ⟶ St B) ≅ π ≫ p')
    :
    let P := fun (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St M.X).obj T) =>
      ∀ (x y : (St U).obj T) (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        ((π.app T).toFunctor.obj y ≅ z) →
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a
    ∀ (T : Scheme.{0}) (z : (St M.X).obj ⟨op T⟩) (R : Sieve T),
      R ∈ Scheme.fppfTopology T →
      (∀ (W : Scheme.{0}) (u : W ⟶ T), R u →
        P ⟨op W⟩ (((St M.X).map u.op.toLoc).toFunctor.obj z)) → P ⟨op T⟩ z := by
  let δApp (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St U).obj T) :
      (p.app T).toFunctor.obj ((π.app T).toFunctor.obj x) ⟶
        (p'.app T).toFunctor.obj ((π.app T).toFunctor.obj x) :=
    (δ.hom.as.app T).toNatTrans.app x
  have hδ_nat : ∀ {T₁ T₂ : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : T₁ ⟶ T₂) (x : (St U).obj T₁),
      δApp T₂ (((St U).map f).toFunctor.obj x) ≫
          (p'.app T₂).toFunctor.map (π.naturalityObjIso f x).hom ≫
          (p'.naturalityObjIso f ((π.app T₁).toFunctor.obj x)).hom =
        (p.app T₂).toFunctor.map (π.naturalityObjIso f x).hom ≫
          (p.naturalityObjIso f ((π.app T₁).toFunctor.obj x)).hom ≫
          ((St B).map f).toFunctor.map (δApp T₁ x) := by
    intro T₁ T₂ f x
    have h := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom δ.hom f x
    simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
    rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom,
      Pseudofunctor.StrongTrans.naturalityObjIso_hom]
    exact h.trans (Category.assoc _ _ _)
  intro P T z R hR h x y a e
  apply Pseudofunctor.IsPrestack.hom_ext (F := St B) hR
  intro W u hu
  let f := u.op.toLoc
  let b := ((St M.X).map f).toFunctor.map a
  have hloc := h W u hu _ _ ((π.naturalityObjIso f x).hom ≫ b ≫ (π.naturalityObjIso f y).inv)
    (π.naturalityObjIso f y ≪≫ ((St M.X).map f).toFunctor.mapIso e)
  have ht := (projection_cell_conjugate (p.app ⟨op W⟩).toFunctor (p'.app ⟨op W⟩).toFunctor
    (π.naturalityObjIso f x) (π.naturalityObjIso f y)
    (δApp _ (((St U).map f).toFunctor.obj x)) (δApp _ (((St U).map f).toFunctor.obj y)) b).mpr hloc
  have step (v : (St U).obj ⟨op T⟩) :
      (p.app ⟨op W⟩).toFunctor.map (π.naturalityObjIso f v).inv ≫
        δApp _ (((St U).map f).toFunctor.obj v) ≫
        (p'.app ⟨op W⟩).toFunctor.map (π.naturalityObjIso f v).hom ≫
        (p'.naturalityObjIso f ((π.app _).toFunctor.obj v)).hom =
      (p.naturalityObjIso f ((π.app _).toFunctor.obj v)).hom ≫
        ((St B).map f).toFunctor.map (δApp _ v) := by
    rw [hδ_nat, ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have H := congrArg (· ≫ (p'.naturalityObjIso f ((π.app _).toFunctor.obj y)).hom) ht
  dsimp only [b] at H
  simp only [Category.assoc] at H
  rw [step, p'.naturalityObjIso_hom_naturality, p.naturalityObjIso_hom_naturality_assoc] at H
  have hx := congrArg (· ≫ ((St B).map f).toFunctor.map ((p'.app _).toFunctor.map a)) (step x)
  simp only [Category.assoc] at hx
  rw [hx] at H
  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact (cancel_epi _).mp H

end HodgeAtoms.Stack
