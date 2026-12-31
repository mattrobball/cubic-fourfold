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

/-- Two morphisms out of a triple tensor product of module sheaves that agree on triple pure
tensors of sections are equal. -/
theorem tensorExt3_tmulRight {X : Scheme.{u}} {F L G P : X.Modules} {f g : (F ⊗ L) ⊗ G ⟶ P}
    (h : ∀ (W : X.Opens) (a : Γ(F, W)) (b : Γ(L, W)) (c : Γ(G, W)),
      f.app W (tmulRight (F ⊗ L) c (tmulRight F b a)) =
        g.app W (tmulRight (F ⊗ L) c (tmulRight F b a))) : f = g := by
  have htmul : ∀ {Y : Scheme.{u}} {M N : Y.Modules} (W : Y.Opens) (t : Γ(M, W)) (e : Γ(N, W)),
      Scheme.Modules.Hom.app (X := Y) (M.tensorUnderlyingIso N).inv W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          (M.val ⊗ N.val)).app (op W) (t ⊗ₜ e)) = tmulRight M e t := by
    intro Y M N W t e
    have hiu : ((M.tensorUnderlyingIso N).hom ≫ (M.tensorUnderlyingIso N).inv :
        (M ⊗ N) ⟶ (M ⊗ N)) = 𝟙 (M ⊗ N) := Iso.hom_inv_id _
    rw [← Scheme.Modules.tensorUnderlyingIso_hom_app_tmulRight M e t,
      ← ConcreteCategory.comp_apply,
      ← Scheme.Modules.Hom.comp_app (φ := (M.tensorUnderlyingIso N).hom)
        (ψ := (M.tensorUnderlyingIso N).inv), hiu]
    rfl
  have e1 : ∀ {Y : Scheme.{u}} {M N Q : Y.Modules} (φ : M ⊗ N ⟶ Q) (W : Y.Opens)
      (t : Γ(M, W)) (e : Γ(N, W)),
      ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv
        (M.val ⊗ N.val) Q ((M.tensorUnderlyingIso N).inv ≫ φ)).app (op W) (t ⊗ₜ e) =
        φ.app W (tmulRight M e t) := by
    intro Y M N Q φ W t e
    have hmid : Scheme.Modules.Hom.app (X := Y)
        ((M.tensorUnderlyingIso N).inv ≫ φ) W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          (M.val ⊗ N.val)).app (op W) (t ⊗ₜ e)) =
        φ.app W (Scheme.Modules.Hom.app (X := Y) (M.tensorUnderlyingIso N).inv W
          (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
            (M.val ⊗ N.val)).app (op W) (t ⊗ₜ e))) := by
      rw [Scheme.Modules.Hom.comp_app (φ := (M.tensorUnderlyingIso N).inv) (ψ := φ)]
      rfl
    have hcomp : Scheme.Modules.Hom.app (X := Y)
        ((M.tensorUnderlyingIso N).inv ≫ φ) W
        (((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          (M.val ⊗ N.val)).app (op W) (t ⊗ₜ e)) = φ.app W (tmulRight M e t) :=
      hmid.trans (congrArg (fun z ↦ φ.app W z) (htmul W t e))
    have hψ : (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).homEquiv
          (M.val ⊗ N.val) Q ((M.tensorUnderlyingIso N).inv ≫ φ) =
        (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
            (M.val ⊗ N.val) ≫
          ((M.tensorUnderlyingIso N).inv ≫ φ).val :=
      Adjunction.homEquiv_apply _ _ _ _
    exact (congrArg (fun θ ↦ θ.app (op W) (t ⊗ₜ e)) hψ).trans hcomp
  have hu1 : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (F.val ⊗ L.val))) := by
    have : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            (F.val ⊗ L.val)) ≫
        (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
          ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (F.val ⊗ L.val))) := by
      rw [show (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ L.val)) ≫
          (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app
            ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (F.val ⊗ L.val)) =
          𝟙 _ from (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).left_triangle_components (F.val ⊗ L.val)]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit.app ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (F.val ⊗ L.val)))
  have hu2 : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (F.tensorUnderlyingIso L).inv.val) := by
    have : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
          (F.tensorUnderlyingIso L).inv.val ≫
        (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf (F ⊗ L)).hom) := by
      rw [TauCeti.SheafOfModules.sheafificationIso_hom_naturality (F.tensorUnderlyingIso L).inv]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (TauCeti.SheafOfModules.sheafificationIso X.ringCatSheaf (F ⊗ L)).hom
  have hu : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val)) := by
    have hcomp : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
          ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ L.val) ≫
            (F.tensorUnderlyingIso L).inv.val) =
        (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ L.val)) ≫
          (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (F.tensorUnderlyingIso L).inv.val :=
      Functor.map_comp _ _ _
    rw [hcomp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hu1 hu2
  have hiso : IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val))) := by
    have : IsIso ((Functor.Monoidal.μIso (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj))
          (F.val ⊗ L.val) G.val).hom ≫
        (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
          (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
              (F.val ⊗ L.val) ≫
            (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val))) := by
      rw [Functor.Monoidal.μIso_hom, ← CategoryTheory.Functor.LaxMonoidal.μ_natural]
      infer_instance
    exact IsIso.of_isIso_comp_left
      ((Functor.Monoidal.μIso (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)) (F.val ⊗ L.val) G.val).hom) _
  have key2 : (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
        ((F ⊗ L).val ⊗ G.val) P (((F ⊗ L).tensorUnderlyingIso G).inv ≫ f) =
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
        ((F ⊗ L).val ⊗ G.val) P (((F ⊗ L).tensorUnderlyingIso G).inv ≫ g) := by
    apply PresheafOfModules.Hom.ext
    funext W
    obtain ⟨W⟩ := W
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      induction a using TensorProduct.inductionOn with
      | tmul t e =>
        have hμ : ((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
                (F.val ⊗ L.val) ≫
              (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)).app (op W)) ((t ⊗ₜ e) ⊗ₜ c) =
            (tmulRight F e t) ⊗ₜ[Γ(X, W)] c := by
          have hμ1 : ((((PresheafOfModules.sheafificationAdjunction
                  (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ L.val) ≫
                (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)).app (op W)) ((t ⊗ₜ e) ⊗ₜ c) =
              (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
                  (F.val ⊗ L.val) ≫
                (F.tensorUnderlyingIso L).inv.val).app (op W) (t ⊗ₜ e)) ⊗ₜ[Γ(X, W)] c := by
            have hswap : (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
                    (F.val ⊗ L.val) ≫
                  (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)) =
                PresheafOfModulesOfCommRing.Monoidal.tensorHom
                  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
                    (F.val ⊗ L.val) ≫
                  (F.tensorUnderlyingIso L).inv.val)) (𝟙 G.val) := rfl
            rw [hswap, PresheafOfModulesOfCommRing.Monoidal.tensorHom_app]
            rfl
          have hμ2 : (((PresheafOfModules.sheafificationAdjunction
                  (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ L.val) ≫
                (F.tensorUnderlyingIso L).inv.val).app (op W)) (t ⊗ₜ e) =
              tmulRight F e t :=
            htmul W t e
          exact hμ1.trans (congrArg₂ (· ⊗ₜ[Γ(X, W)] ·) hμ2 rfl)
        have step1 : ∀ φ : (F ⊗ L) ⊗ G ⟶ P,
            ((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
                (F.val ⊗ L.val) ≫
              (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)) ≫
            (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
              ((F ⊗ L).val ⊗ G.val) P (((F ⊗ L).tensorUnderlyingIso G).inv ≫ φ)).app (op W)
              ((t ⊗ₜ e) ⊗ₜ c) =
            ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
              ((F ⊗ L).val ⊗ G.val) P (((F ⊗ L).tensorUnderlyingIso G).inv ≫ φ)).app (op W)
              (((((PresheafOfModules.sheafificationAdjunction
                  (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ L.val) ≫
                (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)).app (op W)) ((t ⊗ₜ e) ⊗ₜ c)) := by
          intro φ
          rw [PresheafOfModules.comp_app]
          exact ConcreteCategory.comp_apply _ _ _
        have c1 := step1 f
        have c2 := congrArg (fun z ↦ ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv ((F ⊗ L).val ⊗ G.val) P
          (((F ⊗ L).tensorUnderlyingIso G).inv ≫ f)).app (op W) z) hμ
        have c3 := e1 f W (tmulRight F e t) c
        have c4 := h W t e c
        have c5 := e1 g W (tmulRight F e t) c
        have c6 := congrArg (fun z ↦ ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv ((F ⊗ L).val ⊗ G.val) P
          (((F ⊗ L).tensorUnderlyingIso G).inv ≫ g)).app (op W) z) hμ.symm
        have c7 := step1 g
        exact c1.trans (c2.trans (c3.trans (c4.trans (c5.symm.trans (c6.trans c7.symm)))))
      | add x y hx hy =>
        exact (congrArg _ (TensorProduct.add_tmul x y c)).trans
          ((map_add _ _ _).trans ((congrArg₂ _ hx hy).trans
            ((map_add _ _ _).symm.trans (congrArg _ (TensorProduct.add_tmul x y c)).symm)))
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
  have hΦ : (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            (F.val ⊗ L.val) ≫
          (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)) ≫
      (((F ⊗ L).tensorUnderlyingIso G).inv ≫ f) =
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
        (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
            (F.val ⊗ L.val) ≫
          (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)) ≫
      (((F ⊗ L).tensorUnderlyingIso G).inv ≫ g) := by
    apply ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).homEquiv
      ((F.val ⊗ L.val) ⊗ G.val) P).injective
    have hn1 := Adjunction.homEquiv_naturality_left
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj))
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val))
      (((F ⊗ L).tensorUnderlyingIso G).inv ≫ f)
    have hn2 := Adjunction.homEquiv_naturality_left
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj))
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val))
      (((F ⊗ L).tensorUnderlyingIso G).inv ≫ g)
    exact hn1.trans (key2.trans hn2.symm)
  exact (cancel_epi (((F ⊗ L).tensorUnderlyingIso G).inv)).mp ((cancel_epi
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
          (F.val ⊗ L.val) ≫
        (F.tensorUnderlyingIso L).inv.val) ⊗ₘ (𝟙 G.val)))).mp hΦ)

end HodgeAtoms.Nodes.def.relative_proj_serre_twist_algebra

end
