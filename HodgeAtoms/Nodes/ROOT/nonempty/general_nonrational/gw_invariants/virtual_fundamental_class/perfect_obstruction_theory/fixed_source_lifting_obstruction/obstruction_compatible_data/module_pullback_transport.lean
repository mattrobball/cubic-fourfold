module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

open Scheme.Modules in
/-- Transport of a morphism between two pullbacks along two successive chart maps is
transport along their composite. -/
theorem pullback_conj_comp {V W A Y T : Scheme.{u}} (a : A ⟶ Y) (p : A ⟶ T)
    (M : Y.Modules) (N : T.Modules)
    (φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback p).obj N)
    (v : V ⟶ A) (w : W ⟶ V) (u : W ⟶ A) (hu : w ≫ v = u)
    {b : V ⟶ Y} {r : V ⟶ T} {d : W ⟶ Y} {s : W ⟶ T}
    (ha : v ≫ a = b) (hp : v ≫ p = r) (hb : w ≫ b = d) (hr : w ≫ r = s)
    (hd : u ≫ a = d) (hs : u ≫ p = s)
    (ψ : (Scheme.Modules.pullback b).obj M ⟶ (Scheme.Modules.pullback r).obj N)
    (hψ : ψ = (pullbackCongr ha).inv.app M ≫ (pullbackComp v a).inv.app M ≫
      (Scheme.Modules.pullback v).map φ ≫ (pullbackComp v p).hom.app N ≫
      (pullbackCongr hp).hom.app N) :
    (pullbackCongr hb).inv.app M ≫ (pullbackComp w b).inv.app M ≫
      (Scheme.Modules.pullback w).map ψ ≫
      (pullbackComp w r).hom.app N ≫ (pullbackCongr hr).hom.app N =
    (pullbackCongr hd).inv.app M ≫ (pullbackComp u a).inv.app M ≫
      (Scheme.Modules.pullback u).map φ ≫ (pullbackComp u p).hom.app N ≫
      (pullbackCongr hs).hom.app N := by
  subst ψ u b r d s
  have hn : (Scheme.Modules.pullback w).map ((Scheme.Modules.pullback v).map φ) ≫
        (pullbackComp w v).hom.app _ =
      (pullbackComp w v).hom.app _ ≫ (Scheme.Modules.pullback (w ≫ v)).map φ :=
    (pullbackComp w v).hom.naturality φ
  simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, Category.id_comp, Category.comp_id,
    Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback w).map ((Scheme.Modules.pullback v).map φ))
    ((pullbackComp w v).hom.app _), hn]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- Evaluating a transported morphism between pullbacks at a section pulled back along
the chart map and pushed forward by the unit commutes with transport: the identity
transports on the differential side cancel, and the unit is natural. -/
theorem pullback_conj_eval {U₁ U₂ Y T₁ T₂ : Scheme.{u}} (s : U₁ ⟶ U₂) (y₂ : U₂ ⟶ Y)
    (y₁ : U₁ ⟶ Y) (t₂ : U₂ ⟶ T₂) (t₁ : U₁ ⟶ T₁) (a : T₁ ⟶ T₂)
    (ey : s ≫ y₂ = y₁) (et : s ≫ t₂ = t₁ ≫ a)
    {Ω : Y.Modules} {J₂ : T₂.Modules} {J₁ : T₁.Modules}
    (m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    {θ₂ : (Scheme.Modules.pullback y₂).obj Ω ⟶ (Scheme.Modules.pullback t₂).obj J₂}
    (x : Γ((Scheme.Modules.pullback y₂).obj Ω, ⊤)) :
    (((Scheme.Modules.pullbackCongr ey).inv.app Ω ≫
        (Scheme.Modules.pullbackComp s y₂).inv.app Ω ≫
        (Scheme.Modules.pullback s).map θ₂ ≫ (Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
        (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
        (Scheme.Modules.pullback t₁).map m).app ⊤
      (((Scheme.Modules.pullbackComp s y₂).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr ey).hom.app Ω).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            ((Scheme.Modules.pullback y₂).obj Ω)).app ⊤ x))) =
    (((Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
        (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
        (Scheme.Modules.pullback t₁).map m).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            ((Scheme.Modules.pullback t₂).obj J₂)).app ⊤ (θ₂.app ⊤ x))) := by
  have hunit : (((Scheme.Modules.pushforward s).map ((Scheme.Modules.pullback s).map θ₂)).app ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            ((Scheme.Modules.pullback y₂).obj Ω)).app ⊤ x) =
      (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app
            ((Scheme.Modules.pullback t₂).obj J₂)).app ⊤ (θ₂.app ⊤ x)) := by
    have h := congrArg (fun f => f.app ⊤ x)
      ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.naturality θ₂)
    simp only [Scheme.Modules.Hom.comp_app, LinearMap.comp_apply,
      CategoryTheory.Category.assoc] at h
    exact h.symm
  have hcancel : ∀ z : Γ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback y₂).obj Ω), ⊤),
      ((Scheme.Modules.pullbackCongr ey).inv.app Ω ≫
          (Scheme.Modules.pullbackComp s y₂).inv.app Ω).app ⊤
        (((Scheme.Modules.pullbackComp s y₂).hom.app Ω ≫
            (Scheme.Modules.pullbackCongr ey).hom.app Ω).app ⊤ z) = z := by
    intro z
    have hid : ((Scheme.Modules.pullbackComp s y₂).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr ey).hom.app Ω) ≫
        ((Scheme.Modules.pullbackCongr ey).inv.app Ω ≫
          (Scheme.Modules.pullbackComp s y₂).inv.app Ω) = 𝟙 _ := by
      simp [CategoryTheory.Category.assoc]
    have h := congrArg (fun f => f.app ⊤ z) hid
    exact h
  have hz : ∀ z : Γ((Scheme.Modules.pullback y₁).obj Ω, ⊤),
      (((Scheme.Modules.pullbackCongr ey).inv.app Ω ≫
          (Scheme.Modules.pullbackComp s y₂).inv.app Ω ≫
          (Scheme.Modules.pullback s).map θ₂ ≫ (Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
          (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
          (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
          (Scheme.Modules.pullback t₁).map m).app ⊤ z =
      (((Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
          (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
          (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
          (Scheme.Modules.pullback t₁).map m).app ⊤
        (((Scheme.Modules.pullback s).map θ₂).app ⊤
          (((Scheme.Modules.pullbackCongr ey).inv.app Ω ≫
              (Scheme.Modules.pullbackComp s y₂).inv.app Ω).app ⊤ z)))) := by
    intro z
    rfl
  exact (hz _).trans ((congrArg (fun w =>
      (((Scheme.Modules.pullbackComp s t₂).hom.app J₂ ≫
          (Scheme.Modules.pullbackCongr et).hom.app J₂ ≫
          (Scheme.Modules.pullbackComp t₁ a).inv.app J₂ ≫
          (Scheme.Modules.pullback t₁).map m).app ⊤
        (((Scheme.Modules.pullback s).map θ₂).app ⊤ w))) (hcancel _)).trans
    (congrArg _ hunit))

open Scheme.Modules in
/-- Transport along a chart map of a transported morphism followed by a map on the
ideal side is transport by the composite chart map followed by the same map. -/
theorem pullback_conj_comp_post {U₁ U₁' U₂ U₂' Y T₁ T₂ : Scheme.{u}}
    (s : U₁ ⟶ U₂) (s' : U₁' ⟶ U₂') (u₁ : U₁ ⟶ U₁') (u₂ : U₂ ⟶ U₂') (hu : u₁ ≫ s' = s ≫ u₂)
    (y₂ : U₂ ⟶ Y) (y₂' : U₂' ⟶ Y) (y₁' : U₁' ⟶ Y) (y₁ : U₁ ⟶ Y)
    (ey' : s' ≫ y₂' = y₁') (ey : s ≫ y₂ = y₁) (hu₁y : u₁ ≫ y₁' = y₁) (hu₂y : u₂ ≫ y₂' = y₂)
    (t₂ : U₂ ⟶ T₂) (t₂' : U₂' ⟶ T₂) (t₁' : U₁' ⟶ T₁) (t₁ : U₁ ⟶ T₁) (a : T₁ ⟶ T₂)
    (et' : s' ≫ t₂' = t₁' ≫ a) (et : s ≫ t₂ = t₁ ≫ a) (hu₁t : u₁ ≫ t₁' = t₁)
    (hu₂t : u₂ ≫ t₂' = t₂)
    {Ω : Y.Modules} {J₂ : T₂.Modules} {J₁ : T₁.Modules}
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    {φ : (Scheme.Modules.pullback y₂').obj Ω ⟶ (Scheme.Modules.pullback t₂').obj J₂} :
    (pullbackCongr hu₁y).inv.app Ω ≫ (pullbackComp u₁ y₁').inv.app Ω ≫
      (Scheme.Modules.pullback u₁).map
        ((pullbackCongr ey').inv.app Ω ≫ (pullbackComp s' y₂').inv.app Ω ≫
          (Scheme.Modules.pullback s').map φ ≫ (pullbackComp s' t₂').hom.app J₂ ≫
          (pullbackCongr et').hom.app J₂ ≫ (pullbackComp t₁' a).inv.app J₂ ≫
          (Scheme.Modules.pullback t₁').map mm) ≫
      (pullbackComp u₁ t₁').hom.app J₁ ≫ (pullbackCongr hu₁t).hom.app J₁ =
    (pullbackCongr ey).inv.app Ω ≫ (pullbackComp s y₂).inv.app Ω ≫
      (Scheme.Modules.pullback s).map
        ((pullbackCongr hu₂y).inv.app Ω ≫ (pullbackComp u₂ y₂').inv.app Ω ≫
          (Scheme.Modules.pullback u₂).map φ ≫ (pullbackComp u₂ t₂').hom.app J₂ ≫
          (pullbackCongr hu₂t).hom.app J₂) ≫
      (pullbackComp s t₂).hom.app J₂ ≫ (pullbackCongr et).hom.app J₂ ≫
      (pullbackComp t₁ a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁).map mm := by
  have hr : u₁ ≫ (t₁' ≫ a) = t₁ ≫ a := by rw [← Category.assoc, hu₁t]
  have hd : (u₁ ≫ s') ≫ y₂' = y₁ := by rw [Category.assoc, ey', hu₁y]
  have hs : (u₁ ≫ s') ≫ t₂' = t₁ ≫ a := by rw [Category.assoc, et', ← Category.assoc, hu₁t]
  have h1 := pullback_conj_comp y₂' t₂' Ω J₂ φ u₂ s (u₁ ≫ s') hu.symm hu₂y hu₂t ey et hd hs
    _ rfl
  have h2 := pullback_conj_comp y₂' t₂' Ω J₂ φ s' u₁ (u₁ ≫ s') rfl ey' et' hu₁y hr hd hs
    _ rfl
  have hmid : (pullbackCongr hr).inv.app J₂ ≫ (pullbackComp u₁ (t₁' ≫ a)).inv.app J₂ ≫
        (Scheme.Modules.pullback u₁).map
          ((pullbackComp t₁' a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁').map mm) ≫
        (pullbackComp u₁ t₁').hom.app J₁ ≫ (pullbackCongr hu₁t).hom.app J₁ =
      (pullbackComp t₁ a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁).map mm := by
    subst hu₁t
    simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
      NatTrans.id_app, Category.id_comp, Category.comp_id,
      Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
      pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
    apply (cancel_epi ((Scheme.Modules.pullbackComp (u₁ ≫ t₁') a).inv.app J₂)).mpr
    have hn := (pullbackComp u₁ t₁').hom.naturality mm
    simp only [Functor.comp_map] at hn
    rw [hn, ← CategoryTheory.Category.assoc, Iso.inv_hom_id_app,
      CategoryTheory.Category.id_comp]
  calc (pullbackCongr hu₁y).inv.app Ω ≫ (pullbackComp u₁ y₁').inv.app Ω ≫
        (Scheme.Modules.pullback u₁).map
          ((pullbackCongr ey').inv.app Ω ≫ (pullbackComp s' y₂').inv.app Ω ≫
            (Scheme.Modules.pullback s').map φ ≫ (pullbackComp s' t₂').hom.app J₂ ≫
            (pullbackCongr et').hom.app J₂ ≫ (pullbackComp t₁' a).inv.app J₂ ≫
            (Scheme.Modules.pullback t₁').map mm) ≫
        (pullbackComp u₁ t₁').hom.app J₁ ≫ (pullbackCongr hu₁t).hom.app J₁
      = ((pullbackCongr hu₁y).inv.app Ω ≫ (pullbackComp u₁ y₁').inv.app Ω ≫
          (Scheme.Modules.pullback u₁).map
            ((pullbackCongr ey').inv.app Ω ≫ (pullbackComp s' y₂').inv.app Ω ≫
              (Scheme.Modules.pullback s').map φ ≫ (pullbackComp s' t₂').hom.app J₂ ≫
              (pullbackCongr et').hom.app J₂) ≫
          (pullbackComp u₁ (t₁' ≫ a)).hom.app J₂ ≫ (pullbackCongr hr).hom.app J₂) ≫
        ((pullbackCongr hr).inv.app J₂ ≫ (pullbackComp u₁ (t₁' ≫ a)).inv.app J₂ ≫
          (Scheme.Modules.pullback u₁).map
            ((pullbackComp t₁' a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁').map mm) ≫
          (pullbackComp u₁ t₁').hom.app J₁ ≫ (pullbackCongr hu₁t).hom.app J₁) := by
        simp [Functor.map_comp, Category.assoc]
    _ = ((pullbackCongr hu₁y).inv.app Ω ≫ (pullbackComp u₁ y₁').inv.app Ω ≫
          (Scheme.Modules.pullback u₁).map
            ((pullbackCongr ey').inv.app Ω ≫ (pullbackComp s' y₂').inv.app Ω ≫
              (Scheme.Modules.pullback s').map φ ≫ (pullbackComp s' t₂').hom.app J₂ ≫
              (pullbackCongr et').hom.app J₂) ≫
          (pullbackComp u₁ (t₁' ≫ a)).hom.app J₂ ≫ (pullbackCongr hr).hom.app J₂) ≫
        ((pullbackComp t₁ a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁).map mm) := by
        rw [hmid]
    _ = ((pullbackCongr ey).inv.app Ω ≫ (pullbackComp s y₂).inv.app Ω ≫
          (Scheme.Modules.pullback s).map
            ((pullbackCongr hu₂y).inv.app Ω ≫ (pullbackComp u₂ y₂').inv.app Ω ≫
              (Scheme.Modules.pullback u₂).map φ ≫ (pullbackComp u₂ t₂').hom.app J₂ ≫
              (pullbackCongr hu₂t).hom.app J₂) ≫
          (pullbackComp s t₂).hom.app J₂ ≫ (pullbackCongr et).hom.app J₂) ≫
        ((pullbackComp t₁ a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁).map mm) := by
        rw [h2, ← h1]
    _ = (pullbackCongr ey).inv.app Ω ≫ (pullbackComp s y₂).inv.app Ω ≫
          (Scheme.Modules.pullback s).map
            ((pullbackCongr hu₂y).inv.app Ω ≫ (pullbackComp u₂ y₂').inv.app Ω ≫
              (Scheme.Modules.pullback u₂).map φ ≫ (pullbackComp u₂ t₂').hom.app J₂ ≫
              (pullbackCongr hu₂t).hom.app J₂) ≫
          (pullbackComp s t₂).hom.app J₂ ≫ (pullbackCongr et).hom.app J₂ ≫
          (pullbackComp t₁ a).inv.app J₂ ≫ (Scheme.Modules.pullback t₁).map mm := by
        simp [Category.assoc]

/-- Pullbacks commute with addition of middle morphisms in a preadditive category. -/
theorem pre_post_add {C : Type*} [Category C] [Preadditive C] {W X Y Z : C}
    (L : W ⟶ X) (R : Y ⟶ Z) (m n : X ⟶ Y) :
    L ≫ (m + n) ≫ R = L ≫ m ≫ R + L ≫ n ≫ R := by
  simp only [Preadditive.add_comp, Preadditive.comp_add]

end HodgeAtoms.Stack
