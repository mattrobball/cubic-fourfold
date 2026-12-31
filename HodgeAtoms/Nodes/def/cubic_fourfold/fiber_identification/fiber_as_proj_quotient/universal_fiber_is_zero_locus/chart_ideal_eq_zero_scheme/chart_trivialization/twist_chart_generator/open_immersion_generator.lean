module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `u : Y ⟶ X` be an open immersion with image `U = u.opensRange`, `F` an `𝒪_X`-module and
`s` a global section of `F` such that `e ↦ e • s|_W` is bijective `Γ(X, W) → Γ(F, W)` for every
open `W ≤ U`. Write `u^* t` for the image of a global section `t` under the unit
`F ⟶ u_* u^* F`. Then: (1) the map `𝒪_Y → u^* F`, `1 ↦ u^* s` exists and is an isomorphism;
(2) if `t|_U = c • s|_U` with `c : Γ(X, U)`, then `u^* t = u^♯_U c • u^* s`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.open_immersion_generator"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.open_immersion_generator»
    {X Y : Scheme.{u}} (u : Y ⟶ X) [IsOpenImmersion u] (F : X.Modules) (s : Γ(F, ⊤))
    (hs : ∀ W : X.Opens, W ≤ u.opensRange →
      Function.Bijective (fun e : Γ(X, W) => e • F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op s)) :
    ((∃ ψ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
          (Scheme.Modules.pullback u).obj F,
        ψ.app ⊤ (1 : Γ(Y, ⊤)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s) ∧
      ∀ ψ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶
          (Scheme.Modules.pullback u).obj F,
        ψ.app ⊤ (1 : Γ(Y, ⊤)) =
          ((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s → IsIso ψ) ∧
    ∀ (t : Γ(F, ⊤)) (c : Γ(X, u.opensRange)),
      F.presheaf.map (homOfLE le_top : u.opensRange ⟶ ⊤).op t =
          c • F.presheaf.map (homOfLE le_top : u.opensRange ⟶ ⊤).op s →
        (show Γ((Scheme.Modules.pullback u).obj F, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ t) =
          u.appLE u.opensRange ⊤ (by simp) c •
            (show Γ((Scheme.Modules.pullback u).obj F, ⊤) from
              ((Scheme.Modules.pullbackPushforwardAdjunction u).unit.app F).app ⊤ s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction u
  let θ := Scheme.Modules.restrictFunctorIsoPullback u
  -- The pullback of a global section is the image of its restriction to `u(Y)` under `θ`.
  have key : ∀ t : Γ(F, ⊤), (adj.unit.app F).app ⊤ t =
      (θ.hom.app F).app ⊤ (F.presheaf.map (homOfLE le_top : u ''ᵁ ⊤ ⟶ ⊤).op t) := by
    intro t
    have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction u) adj F
    exact (congrArg (fun f => f.app ⊤ t) h).symm
  -- The morphism `𝒪_X → F`, `1 ↦ s`.
  let σ : F.val.sections := PresheafOfModules.sectionsMk
    (fun V => F.presheaf.map (homOfLE le_top : V.unop ⟶ ⊤).op s) (by
      intro V V' i
      change F.presheaf.map i (F.presheaf.map _ s) = _
      rw [← CategoryTheory.comp_apply, ← F.presheaf.map_comp]
      rfl)
  let φ : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶ F :=
    (SheafOfModules.unitHomEquiv F).symm σ
  have hφ : ∀ (W : X.Opens) (e : Γ(X, W)),
      φ.app W e = e • F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op s := by
    intro W e
    have h1 : φ.app W (1 : Γ(X, W)) = F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op s := by
      have := SheafOfModules.unitHomEquiv_apply_coe F φ (Opposite.op W)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    rw [← h1, ← Scheme.Modules.Hom.app_smul]
    congr 1
    exact (mul_one e).symm
  -- Its restriction to `Y`, precomposed with `𝒪_Y ≅ 𝒪_X|_Y`.
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let ψR : OY ⟶ (Scheme.Modules.restrictFunctor u).obj F :=
    (Scheme.Modules.restrictUnitIso u).inv ≫ (Scheme.Modules.restrictFunctor u).map φ
  have hψR : ∀ (V : Y.Opens) (x : Γ(Y, V)), ψR.app V x =
      (u.appIso V).inv x • F.presheaf.map (homOfLE le_top : u ''ᵁ V ⟶ ⊤).op s :=
    fun V x => hφ (u ''ᵁ V) ((u.appIso V).inv x)
  have isoR : IsIso ψR := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have hb := hs (u ''ᵁ V) (u.image_le_opensRange V)
    have hfun : ⇑(ψR.app V) = (fun e : Γ(X, u ''ᵁ V) =>
        e • F.presheaf.map (homOfLE le_top : u ''ᵁ V ⟶ ⊤).op s) ∘ (u.appIso V).inv :=
      funext (hψR V)
    rw [hfun]
    exact hb.comp ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
  -- A morphism out of `𝒪_Y` is determined by the image of `1` on global sections.
  have uniq : ∀ (M : Y.Modules) (χ χ' : OY ⟶ M),
      χ.app ⊤ (1 : Γ(Y, ⊤)) = χ'.app ⊤ (1 : Γ(Y, ⊤)) → χ = χ' := by
    intro M χ χ' h
    apply (SheafOfModules.unitHomEquiv M).injective
    apply Subtype.ext
    funext U
    have h1 := ((SheafOfModules.unitHomEquiv M) χ).property (homOfLE le_top : U.unop ⟶ ⊤).op
    have h2 := ((SheafOfModules.unitHomEquiv M) χ').property (homOfLE le_top : U.unop ⟶ ⊤).op
    exact h1.symm.trans ((congrArg _ h).trans h2)
  let ψ : OY ⟶ (Scheme.Modules.pullback u).obj F := ψR ≫ θ.hom.app F
  have hψ1 : ψ.app ⊤ (1 : Γ(Y, ⊤)) = (adj.unit.app F).app ⊤ s := by
    rw [key]
    change (θ.hom.app F).app ⊤ (ψR.app ⊤ (1 : Γ(Y, ⊤))) = _
    rw [hψR, map_one, one_smul]
  refine ⟨⟨⟨ψ, hψ1⟩, fun ψ' hψ' => ?_⟩, fun t c htc => ?_⟩
  · rw [uniq _ ψ' ψ (hψ'.trans hψ1.symm)]
    exact IsIso.comp_isIso
  · have hc : (u.appIso ⊤).inv (u.appLE u.opensRange ⊤ (by simp) c) =
        X.presheaf.map (homOfLE (u.image_le_opensRange ⊤)).op c := by
      have h : (u.appIso ⊤).hom (X.presheaf.map (homOfLE (u.image_le_opensRange ⊤)).op c) =
          u.appLE u.opensRange ⊤ (by simp) c := by
        rw [Scheme.Hom.appIso_hom', ← CategoryTheory.comp_apply, Scheme.Hom.map_appLE]
      rw [← h, Iso.hom_inv_id_apply]
    have e1 : ∀ x : Γ(F, ⊤), F.presheaf.map (homOfLE le_top : u ''ᵁ ⊤ ⟶ ⊤).op x =
        F.presheaf.map (homOfLE (u.image_le_opensRange ⊤)).op
          (F.presheaf.map (homOfLE le_top : u.opensRange ⟶ ⊤).op x) := by
      intro x
      rw [← CategoryTheory.comp_apply, ← F.presheaf.map_comp]
      rfl
    have ht : F.presheaf.map (homOfLE le_top : u ''ᵁ ⊤ ⟶ ⊤).op t =
        X.presheaf.map (homOfLE (u.image_le_opensRange ⊤)).op c •
          F.presheaf.map (homOfLE le_top : u ''ᵁ ⊤ ⟶ ⊤).op s := by
      rw [e1 t, e1 s, htc, Scheme.Modules.map_smul]
    rw [key t, key s, ht, ← hc]
    exact Scheme.Modules.Hom.app_smul (θ.hom.app F) (u.appLE u.opensRange ⊤ (by simp) c) _
