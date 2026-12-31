module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api

import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face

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

private theorem cocycle_inverse {C : Type*} [Category* C] {x₀ x₁ x₂ x₃ y₁ y₂ y₃ z₀ z₁ z₂ z₃ w : C}
    (a : x₀ ≅ x₁) (b : x₁ ≅ x₂) (c : x₂ ≅ x₃) (d : y₁ ≅ y₂) (e : y₂ ≅ y₃) (f : y₃ ≅ z₀)
    (g : z₁ ≅ z₂) (k : z₂ ≅ z₃) (l : z₃ ≅ w) (A : x₃ = w) (B : x₀ = y₁) (E : z₀ = z₁)
    (h : a.hom ≫ b.hom ≫ c.hom ≫ eqToHom A =
      (eqToHom B ≫ d.hom ≫ e.hom ≫ f.hom) ≫ eqToHom E ≫ g.hom ≫ k.hom ≫ l.hom) :
    c.inv ≫ b.inv ≫ a.inv =
      eqToHom A ≫ l.inv ≫ k.inv ≫ g.inv ≫ eqToHom E.symm ≫ f.inv ≫ e.inv ≫ d.inv ≫
        eqToHom B.symm := by
  subst A B E
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  have h' : (a ≪≫ b ≪≫ c) = (d ≪≫ e ≪≫ f) ≪≫ (g ≪≫ k ≪≫ l) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Category.assoc] using h
  have h'' := congrArg Iso.inv h'
  simpa only [Iso.trans_inv, Category.assoc] using h''

/-- The cocycle law of a linearization, inverted, for abstract pull-back functors. -/
private theorem cocycle_general {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (pr a : C ⥤ D) (mW aw fD : D ⥤ T) (Hma Hmp Haa Hap Hfa Hfp : C ⥤ T)
    (α₁ : a ⋙ mW ≅ Hma) (γ₁ : pr ⋙ mW ≅ Hmp) (α₂ : a ⋙ aw ≅ Haa) (γ₂ : pr ⋙ aw ≅ Hap)
    (α₃ : a ⋙ fD ≅ Hfa) (γ₃ : pr ⋙ fD ≅ Hfp) (M : C) (lin : pr.obj M ≅ a.obj M)
    (A : Hmp.obj M = Hfp.obj M) (B : Hma.obj M = Haa.obj M) (E : Hap.obj M = Hfa.obj M)
    (A' : Hmp.obj M = Hfp.obj M) (B' : Haa.obj M = Hma.obj M) (E' : Hfa.obj M = Hap.obj M)
    (t : Hmp.obj M ⟶ Hfp.obj M) (ht : t = eqToHom A')
    (h : α₁.inv.app M ≫ mW.map lin.inv ≫ γ₁.hom.app M ≫ eqToHom A =
      (eqToHom B ≫ α₂.inv.app M ≫ aw.map lin.inv ≫ γ₂.hom.app M) ≫ eqToHom E ≫
        α₃.inv.app M ≫ fD.map lin.inv ≫ γ₃.hom.app M) :
    γ₁.inv.app M ≫ mW.map lin.hom ≫ α₁.hom.app M =
      t ≫ γ₃.inv.app M ≫ fD.map lin.hom ≫ α₃.hom.app M ≫ eqToHom E' ≫
        γ₂.inv.app M ≫ aw.map lin.hom ≫ α₂.hom.app M ≫ eqToHom B' := by
  subst t
  exact cocycle_inverse (α₁.app M).symm (mW.mapIso lin).symm (γ₁.app M) (α₂.app M).symm
    (aw.mapIso lin).symm (γ₂.app M) (α₃.app M).symm (fD.mapIso lin).symm (γ₃.app M) A B E h

/-- A pull-back of the identity between the two halves of a composite pull-back is the identity. -/
private theorem refl_general {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (a : C ⥤ D) (mW aw : D ⥤ T) (H H' : C ⥤ T) (α : a ⋙ mW ≅ H) (β : a ⋙ aw ≅ H') (M : C)
    (e : H.obj M = H'.obj M) (e' : H'.obj M = H.obj M)
    (t : H.obj M ⟶ H'.obj M) (ht : t = eqToHom e) :
    α.inv.app M ≫ mW.map (Iso.refl (a.obj M)).hom ≫ α.hom.app M =
      t ≫ β.inv.app M ≫ aw.map (Iso.refl (a.obj M)).hom ≫ β.hom.app M ≫ eqToHom e' := by
  subst t
  have h1 : α.inv.app M ≫ mW.map (Iso.refl (a.obj M)).hom ≫ α.hom.app M = 𝟙 (H.obj M) := by
    simp only [Iso.refl_hom]
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact Iso.inv_hom_id_app α M
  have h2 : β.inv.app M ≫ aw.map (Iso.refl (a.obj M)).hom ≫ β.hom.app M = 𝟙 (H'.obj M) := by
    simp only [Iso.refl_hom]
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact Iso.inv_hom_id_app β M
  rw [h1, reassoc_of% h2, eqToHom_trans, eqToHom_refl]

variable {DX TX : StackInGroupoids.{u}}

/-- A pull-back of the identity between the two halves of a composite pull-back is the identity. -/
private theorem reflAppForRestriction {C D T : Type*} [Category* C] [Category* D] [Category* T]
    (a : C ⥤ D) (mW : D ⥤ T) (H : C ⥤ T) (α : a ⋙ mW ≅ H) (M : C)
    {B P : T} (e : H.obj M = B) (t : B ⟶ H.obj M) (ht : t = eqToHom e.symm)
    (f : B ⟶ P) :
    f = t ≫ α.inv.app M ≫ mW.map (Iso.refl (a.obj M)).hom ≫ α.hom.app M ≫ eqToHom e ≫ f := by
  subst t B
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc]
  refine (Category.id_comp f).symm.trans (congrArg (fun k => k ≫ f) ?_)
  rw [Category.assoc]
  symm
  simp only [Iso.refl_hom]
  rw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp]
  exact Iso.inv_hom_id_app α M

/-- The first of the three identities of the cocycle law of a linearization. -/
theorem cocycle_step₁ (hX : IsDeligneMumford X)
    (p a : StackInGroupoids.Hom DX X)
    (m b r : StackInGroupoids.Hom TX DX)
    (hDX : IsDeligneMumford DX)
    (hTX : IsDeligneMumford TX) (M : Mod(X))
    (lin : (dmModulePullback (Z := X) p hX hDX).obj M ≅
      (dmModulePullback a hX hDX).obj M)
    (H₀₁ : m.vcomp p =
      r.vcomp p)
    (H₀₂ : r.vcomp a = b.vcomp
      p)
    (H₂₁ : b.vcomp a = m.vcomp a)
    (hlaw : (dmModulePullbackComp m a hTX hDX hX).inv.app M ≫
      (dmModulePullback m hDX hTX).map lin.inv ≫
      (dmModulePullbackComp m
        p
        hTX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M)
        H₀₁) =
    (eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁.symm) ≫
        (dmModulePullbackComp b
          a hTX hDX hX).inv.app M ≫
        (dmModulePullback b
          hDX hTX).map lin.inv ≫
        (dmModulePullbackComp b
          p
          hTX hDX hX).hom.app M) ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M)
        H₀₂.symm) ≫
      ((dmModulePullbackComp r a hTX hDX hX).inv.app M ≫
        (dmModulePullback r hDX hTX).map lin.inv ≫
        (dmModulePullbackComp r
          p
          hTX hDX hX).hom.app M)) :
    (dmModulePullbackComp (W := X) m
          p hTX hDX hX).inv.app M ≫
        (dmModulePullback m hDX hTX).map lin.hom ≫
        (dmModulePullbackComp m a hTX hDX hX).hom.app M =
      (etalePullbackTwoIso hX hTX (eqc H₀₁)).hom.app M ≫
        (dmModulePullbackComp (W := X) r
          p hTX hDX hX).inv.app M ≫
        (dmModulePullback r hDX hTX).map lin.hom ≫
        (dmModulePullbackComp r a hTX hDX hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₂) ≫
        (dmModulePullbackComp (W := X) b
          p hTX hDX hX).inv.app M ≫
        (dmModulePullback b hDX hTX).map lin.hom ≫
        (dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁) := by
  exact cocycle_general (dmModulePullback p hX hDX) (dmModulePullback a hX hDX)
    (dmModulePullback m hDX hTX) (dmModulePullback b hDX hTX) (dmModulePullback r hDX hTX)
    (dmModulePullback (m.vcomp a) hX hTX) (dmModulePullback (m.vcomp p) hX hTX)
    (dmModulePullback (b.vcomp a) hX hTX) (dmModulePullback (b.vcomp p) hX hTX)
    (dmModulePullback (r.vcomp a) hX hTX) (dmModulePullback (r.vcomp p) hX hTX)
    (dmModulePullbackComp m a hTX hDX hX)
    (dmModulePullbackComp (W := X) m
      p hTX hDX hX)
    (dmModulePullbackComp b a hTX hDX hX)
    (dmModulePullbackComp (W := X) b
      p hTX hDX hX)
    (dmModulePullbackComp r a hTX hDX hX)
    (dmModulePullbackComp (W := X) r
      p hTX hDX hX)
    M lin
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₁)
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁.symm)
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₂.symm)
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₁)
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁)
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₂)
    ((etalePullbackTwoIso hX hTX (eqc H₀₁)).hom.app M)
    (etalePullbackTwoIso_eqc hX hTX H₀₁ M) hlaw

/-- The second of the three identities of the cocycle law of a linearization. -/
theorem cocycle_step₂ (hX : IsDeligneMumford X)
    (a : StackInGroupoids.Hom DX X)
    (m b : StackInGroupoids.Hom TX DX)
    (hDX : IsDeligneMumford DX)
    (hTX : IsDeligneMumford TX) (M : Mod(X))
    (H₂₁ : b.vcomp a = m.vcomp a) :
    (dmModulePullbackComp m a hTX hDX hX).inv.app M ≫
        (dmModulePullback m hDX hTX).map
          (Iso.refl ((dmModulePullback a hX hDX).obj M)).hom ≫
        (dmModulePullbackComp m a hTX hDX hX).hom.app M =
      (etalePullbackTwoIso hX hTX (eqc H₂₁.symm)).hom.app M ≫
        (dmModulePullbackComp b a hTX hDX hX).inv.app M ≫
        (dmModulePullback b hDX hTX).map
          (Iso.refl ((dmModulePullback a hX hDX).obj M)).hom ≫
        (dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁) := by
  exact refl_general (dmModulePullback a hX hDX)
    (dmModulePullback m hDX hTX) (dmModulePullback b hDX hTX)
    (dmModulePullback (m.vcomp a) hX hTX) (dmModulePullback (b.vcomp a) hX hTX) (dmModulePullbackComp m a hTX hDX hX)
    (dmModulePullbackComp b a hTX hDX hX) M
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁.symm)
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁)
    ((etalePullbackTwoIso hX hTX (eqc H₂₁.symm)).hom.app M)
    (etalePullbackTwoIso_eqc hX hTX H₂₁.symm M)

/-- The third of the three identities of the cocycle law of a linearization. -/
theorem cocycle_step₃ (hX : IsDeligneMumford X)
    (p a : StackInGroupoids.Hom DX X)
    (m b r : StackInGroupoids.Hom TX DX)
    (hDX : IsDeligneMumford DX)
    (hTX : IsDeligneMumford TX) (M : Mod(X))
    (lin : (dmModulePullback (Z := X) p hX hDX).obj M ≅
      (dmModulePullback a hX hDX).obj M)
    (H₀₂ : r.vcomp a = b.vcomp
      p)
    (H₂₁ : b.vcomp a = m.vcomp a) :
    (dmModulePullbackComp (W := X) b
          p hTX hDX hX).inv.app M ≫
        (dmModulePullback b hDX hTX).map lin.hom ≫
        (dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁) =
      (etalePullbackTwoIso hX hTX (eqc H₀₂.symm)).hom.app M ≫
        (dmModulePullbackComp r a hTX hDX hX).inv.app M ≫
        (dmModulePullback r hDX hTX).map
          (Iso.refl ((dmModulePullback a hX hDX).obj M)).hom ≫
        (dmModulePullbackComp r a hTX hDX hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₂) ≫
        (dmModulePullbackComp (W := X) b
          p hTX hDX hX).inv.app M ≫
        (dmModulePullback b hDX hTX).map lin.hom ≫
        (dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁) := by
  exact reflAppForRestriction (dmModulePullback a hX hDX)
    (dmModulePullback r hDX hTX) (dmModulePullback (r.vcomp a) hX hTX)
    (dmModulePullbackComp r a hTX hDX hX) M
    (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₀₂)
    ((etalePullbackTwoIso hX hTX (eqc H₀₂.symm)).hom.app M)
    (etalePullbackTwoIso_eqc hX hTX H₀₂.symm M)
    ((dmModulePullbackComp b p hTX hDX hX).inv.app M ≫
      (dmModulePullback b hDX hTX).map lin.hom ≫
      (dmModulePullbackComp b a hTX hDX hX).hom.app M ≫
      eqToHom (congrArg (fun k => (dmModulePullback k hX hTX).obj M) H₂₁))

end HodgeAtoms.RestrictedModule
