module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.RestrictedModule

universe u

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {X : StackInGroupoids.{u}}

/-- The unit law of a linearization, inverted, for abstract pull-back functors. -/
private theorem unit_general {C D : Type*} [Category* C] [Category* D] (pr a : C ⥤ D) (u : D ⥤ C)
    (Hp Ha I : C ⥤ C) (β : I ≅ 𝟭 C) (αp : pr ⋙ u ≅ Hp) (αa : a ⋙ u ≅ Ha) (M : C)
    (lin : pr.obj M ≅ a.obj M) (e₁ : I.obj M = Hp.obj M) (e₂ : Ha.obj M = I.obj M)
    (e₃ : Ha.obj M = Hp.obj M)
    (t : Ha.obj M ⟶ Hp.obj M) (ht : t = eqToHom e₃)
    (h : β.inv.app M ≫ eqToHom e₁ ≫ αp.inv.app M ≫ u.map lin.hom ≫ αa.hom.app M ≫
      eqToHom e₂ ≫ β.hom.app M = 𝟙 M) :
    αa.inv.app M ≫ u.map (Iso.refl (a.obj M)).hom ≫ 𝟙 (u.obj (a.obj M)) =
      t ≫ αp.inv.app M ≫ u.map lin.hom ≫ 𝟙 (u.obj (a.obj M)) := by
  rw [ht]
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  have h2 := congrArg (fun z => β.hom.app M ≫ z ≫ β.inv.app M) h
  have hβ : β.hom.app M ≫ β.inv.app M = 𝟙 (I.obj M) := Iso.hom_inv_id_app β M
  simp only [Category.assoc, hβ, Category.comp_id, reassoc_of% hβ] at h2
  have hβ' : β.hom.app M ≫ 𝟙 M ≫ β.inv.app M = 𝟙 (I.obj M) := by
    erw [Category.id_comp]
    exact hβ
  replace h2 := h2.trans hβ'

  have h3 : αp.inv.app M ≫ u.map lin.hom ≫ αa.hom.app M = eqToHom e₃.symm := by
    have h4 := congrArg (fun z => eqToHom e₁.symm ≫ z ≫ eqToHom e₂.symm) h2
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] at h4
    exact h4
  have h5 : αp.inv.app M ≫ u.map lin.hom = eqToHom e₃.symm ≫ αa.inv.app M := by
    have hα : αa.hom.app M ≫ αa.inv.app M = 𝟙 (u.obj (a.obj M)) := Iso.hom_inv_id_app αa M
    have h6 := congrArg (fun z => z ≫ αa.inv.app M) h3
    simpa only [Category.assoc, hα, Category.comp_id] using h6
  rw [h5, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact Category.comp_id _

/-- The comparison of module pull-backs along an equality of maps is the equality of modules. -/
theorem etalePullbackTwoIso_eqc {Y X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g : StackInGroupoids.Hom Y X} (e : f = g) (M : Mod(X)) :
    (etalePullbackTwoIso hX hY (eqc e)).hom.app M =
      eqToHom (congrArg (fun k => (dmModulePullback k hX hY).obj M) e) := by
  subst e
  have h : etalePullbackTwoIso hX hY (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f) =
      Iso.refl _ := by
    have h2 := etalePullbackTwoIso_trans hX hY (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f)
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f)
    rw [Iso.refl_trans] at h2
    have h3 := congrArg (fun z => z ≪≫ (etalePullbackTwoIso hX hY
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f)).symm) h2
    simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3.symm
  rw [eqToIso_refl, h]
  rfl

/-- The comparison of module pull-backs along two identifications through a common map. -/
private theorem etalePullbackTwoIso_eqc_symm {Y X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g o : StackInGroupoids.Hom Y X} (a : f = o) (b : g = o)
    (M : Mod(X)) :
    (etalePullbackTwoIso hX hY (eqc a ≪≫ (eqc b).symm)).hom.app M =
      eqToHom (congrArg (fun k => (dmModulePullback k hX hY).obj M) (a.trans b.symm)) := by
  subst a b
  rw [eqToIso_refl, Iso.refl_symm, Iso.trans_refl, ← eqToIso_refl]
  exact etalePullbackTwoIso_eqc hX hY rfl M

variable {DX TX : StackInGroupoids.{u}}

/-- The two sides of the unit law of a linearization agree on the source of the unit section. -/
theorem unit_step (hX : IsDeligneMumford X)
    (p a : StackInGroupoids.Hom DX X) (v : StackInGroupoids.Hom X DX)
    (hDX : IsDeligneMumford DX) (M : Mod(X))
    (lin : (dmModulePullback (Z := X) p hX hDX).obj M ≅
      (dmModulePullback a hX hDX).obj M)
    (Hp : v.vcomp p =
      Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (Ha : v.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (hlaw : (dmModulePullbackId hX).inv.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) Hp.symm) ≫
      (dmModulePullbackComp v
        p
        hX hDX hX).inv.app M ≫
      (dmModulePullback v hDX hX).map lin.hom ≫
      (dmModulePullbackComp v a hX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hX).obj M) Ha) ≫
      (dmModulePullbackId hX).hom.app M = 𝟙 M) :
    (dmModulePullbackComp v a hX hDX hX).inv.app M ≫
        (dmModulePullback v hDX hX).map
          (Iso.refl ((dmModulePullback a hX hDX).obj M)).hom ≫
        𝟙 ((dmModulePullback v hDX hX).obj ((dmModulePullback a hX hDX).obj M)) =
      (etalePullbackTwoIso hX hX (eqc Ha ≪≫ (eqc Hp).symm)).hom.app M ≫
        (dmModulePullbackComp (W := X) v
          p hX hDX hX).inv.app M ≫
        (dmModulePullback v hDX hX).map lin.hom ≫
        𝟙 ((dmModulePullback v hDX hX).obj ((dmModulePullback a hX hDX).obj M)) := by
  exact unit_general (dmModulePullback p hX hDX) (dmModulePullback a hX hDX)
    (dmModulePullback v hDX hX)
    (dmModulePullback (v.vcomp p) hX hX) (dmModulePullback (v.vcomp a) hX hX)
    (dmModulePullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)
    (dmModulePullbackId hX)
    (dmModulePullbackComp (W := X) v p hX hDX hX)
    (dmModulePullbackComp v a hX hDX hX) M lin
    (congrArg (fun k => (dmModulePullback k hX hX).obj M) Hp.symm)
    (congrArg (fun k => (dmModulePullback k hX hX).obj M) Ha)
    (congrArg (fun k => (dmModulePullback k hX hX).obj M) (Ha.trans Hp.symm))
    ((etalePullbackTwoIso hX hX (eqc Ha ≪≫ (eqc Hp).symm)).hom.app M)
    (etalePullbackTwoIso_eqc_symm hX hX Ha Hp M) hlaw

end HodgeAtoms.RestrictedModule
