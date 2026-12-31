module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite Scheme.Modules

namespace HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

universe u

/-- Whiskering on the right acts on pure tensors of sections through the first factor. -/
theorem whiskerRight_app_tmulRight {X : Scheme.{u}} {F F' L : X.Modules} (g : F ⟶ F')
    (W : X.Opens) (e : Γ(L, W)) (t : Γ(F, W)) :
    (g ▷ L).app W (tmulRight F e t) = tmulRight F' e (g.app W t) := by
  rw [tmulRight_apply, tmulRight_apply]
  have h := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor W) g L)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, Scheme.Modules.sectionsFunctor_map] at h
  exact h.symm

/-- Two morphisms out of a tensor product of module sheaves that agree on pure tensors of
sections are equal. -/
theorem tensorExt_tmulRight {X : Scheme.{u}} {F L P : X.Modules} {f g : F ⊗ L ⟶ P}
    (h : ∀ (W : X.Opens) (e : Γ(L, W)) (t : Γ(F, W)),
      f.app W (tmulRight F e t) = g.app W (tmulRight F e t)) : f = g := by
  have htmul : ∀ (W : X.Opens) (t : Γ(F, W)) (e : Γ(L, W)),
      Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val)).app (op W) (t ⊗ₜ e)) = tmulRight F e t := by
    intro W t e
    have hiu : ((F.tensorUnderlyingIso L).hom ≫ (F.tensorUnderlyingIso L).inv :
        (F ⊗ L) ⟶ (F ⊗ L)) = 𝟙 (F ⊗ L) := Iso.hom_inv_id _
    rw [← Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight F e t,
      ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app (φ := (F.tensorUnderlyingIso L).hom)
        (ψ := (F.tensorUnderlyingIso L).inv), hiu]
    rfl
  have e1 : ∀ (φ : F ⊗ L ⟶ P) (W : X.Opens) (t : Γ(F, W)) (e : Γ(L, W)),
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
        (F.val ⊗ L.val) P ((F.tensorUnderlyingIso L).inv ≫ φ)).app (op W) (t ⊗ₜ e) =
        φ.app W (tmulRight F e t) := by
    intro φ W t e
    have hmid : Scheme.Modules.Hom.app (X := X)
        ((F.tensorUnderlyingIso L).inv ≫ φ) W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val)).app (op W) (t ⊗ₜ e)) =
        φ.app W (Scheme.Modules.Hom.app (X := X) (F.tensorUnderlyingIso L).inv W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            (F.val ⊗ L.val)).app (op W) (t ⊗ₜ e))) := by
      rw [Scheme.Modules.Hom.comp_app (φ := (F.tensorUnderlyingIso L).inv) (ψ := φ)]
      rfl
    have hcomp : Scheme.Modules.Hom.app (X := X)
        ((F.tensorUnderlyingIso L).inv ≫ φ) W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val)).app (op W) (t ⊗ₜ e)) = φ.app W (tmulRight F e t) :=
      hmid.trans (congrArg (fun z ↦ φ.app W z) (htmul W t e))
    have hψ : (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
          (F.val ⊗ L.val) P ((F.tensorUnderlyingIso L).inv ≫ φ) =
        (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            (F.val ⊗ L.val) ≫
          ((F.tensorUnderlyingIso L).inv ≫ φ).val :=
      Adjunction.homEquiv_apply _ _ _ _
    exact (congrArg (fun θ ↦ θ.app (op W) (t ⊗ₜ e)) hψ).trans hcomp
  have key : (F.tensorUnderlyingIso L).inv ≫ f = (F.tensorUnderlyingIso L).inv ≫ g := by
    apply ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
      (F.val ⊗ L.val) P).injective
    apply PresheafOfModules.Hom.ext
    funext W
    obtain ⟨W⟩ := W
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul t e => rw [e1 f W t e, e1 g W t e]; exact h W e t
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  exact (cancel_epi (F.tensorUnderlyingIso L).inv).mp key

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
