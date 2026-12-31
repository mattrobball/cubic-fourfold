module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Evaluation

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- Pullback along a scheme morphism, then restriction to an open inside the inverse image,
carries a pure tensor of sections to the pure tensor of the pulled-back sections. The
full-inverse-image case is `Scheme.Hom.δ_app_pullbackSections_μ`; the smaller open is the
form used for both the action and the projection in a character equation. -/
@[blueprint "pullback_sections_le_delta_tmul"]
theorem pullbackSectionsLE_delta_tmul
    {X Y : Scheme} (g : Y ⟶ X) (M N : X.Modules) (U : X.Opens) (V : Y.Opens)
    (hV : V ≤ g ⁻¹ᵁ U) (x : Γ(M, U)) (y : Γ(N, U)) :
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N).app V
        (g.pullbackSectionsLE (M ⊗ N) U V hV
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (x ⊗ₜ y))) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V)
          ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj N)
        (g.pullbackSectionsLE M U V hV x ⊗ₜ g.pullbackSectionsLE N U V hV y) := by
  -- Name every endpoint. `rw` typechecks at a transparency where `sectionsFunctor` does not
  -- unfold, so `Γ(M, U)` and `(sectionsFunctor U).obj M` stop matching.
  let pbM : Y.Modules := (Scheme.Modules.pullback g).obj M
  let pbN : Y.Modules := (Scheme.Modules.pullback g).obj N
  let pbMN : Y.Modules := (Scheme.Modules.pullback g).obj (M ⊗ N)
  let δmn : pbMN ⟶ pbM ⊗ pbN := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N
  let s₀ : Γ(M ⊗ N, U) :=
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U) M N (x ⊗ₜ y)
  let s₁ : Γ(pbMN, g ⁻¹ᵁ U) := g.pullbackSections (M ⊗ N) U s₀
  let s₂ : Γ(pbMN, V) := pbMN.presheaf.map (homOfLE hV).op s₁
  let t₀ : Γ(pbM ⊗ pbN, g ⁻¹ᵁ U) := δmn.app (g ⁻¹ᵁ U) s₁
  let ax : Γ(pbM, g ⁻¹ᵁ U) := g.pullbackSections M U x
  let by₀ : Γ(pbN, g ⁻¹ᵁ U) := g.pullbackSections N U y
  let t₁ : Γ(pbM ⊗ pbN, g ⁻¹ᵁ U) :=
    Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (g ⁻¹ᵁ U)) pbM pbN (ax ⊗ₜ by₀)
  have h3 :
      δmn.app V (g.pullbackSectionsLE (M ⊗ N) U V hV s₀) =
        (pbM ⊗ pbN).presheaf.map (homOfLE hV).op t₁ :=
    calc
      δmn.app V (g.pullbackSectionsLE (M ⊗ N) U V hV s₀)
        = δmn.app V s₂ :=
          congrArg (δmn.app V) (Scheme.Hom.pullbackSectionsLE_apply g (M ⊗ N) U V hV s₀)
      _ = (pbM ⊗ pbN).presheaf.map (homOfLE hV).op t₀ :=
          Scheme.Modules.Hom.naturality_apply δmn (homOfLE hV) s₁
      _ = (pbM ⊗ pbN).presheaf.map (homOfLE hV).op t₁ :=
          congrArg ((pbM ⊗ pbN).presheaf.map (homOfLE hV).op)
            (Scheme.Hom.δ_app_pullbackSections_μ g M U N x y)
  have hlast :
      (pbM ⊗ pbN).presheaf.map (homOfLE hV).op t₁ =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) pbM pbN
          (g.pullbackSectionsLE M U V hV x ⊗ₜ g.pullbackSectionsLE N U V hV y) := by
    have hx :
        g.pullbackSectionsLE M U V hV x = pbM.presheaf.map (homOfLE hV).op ax :=
      Scheme.Hom.pullbackSectionsLE_apply g M U V hV x
    have hy :
        g.pullbackSectionsLE N U V hV y = pbN.presheaf.map (homOfLE hV).op by₀ :=
      Scheme.Hom.pullbackSectionsLE_apply g N U V hV y
    let F : Y.Modules ⥤ PresheafOfModulesOfCommRing Y.presheaf :=
      _root_.SheafOfModules.forget _
    let _ : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
    have hμ (W : Y.Opens) :
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) pbM pbN =
          (Functor.LaxMonoidal.μ F pbM pbN).app (Opposite.op W) := by
      change Functor.LaxMonoidal.μ
          (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (Opposite.op W)) pbM pbN = _
      rw [Functor.LaxMonoidal.comp_μ, TauCeti.PresheafOfModulesOfCommRing.evaluation_μ]
      exact Category.id_comp _
    have hμelem (W : Y.Opens) (p : Γ(pbM, W)) (q : Γ(pbN, W)) :
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) pbM pbN (p ⊗ₜ q) =
          (Functor.LaxMonoidal.μ F pbM pbN).app (Opposite.op W) (p ⊗ₜ q) :=
      congr($(hμ W) (p ⊗ₜ q))
    have hnat := PresheafOfModules.naturality_apply
      (Functor.LaxMonoidal.μ F pbM pbN) (homOfLE hV).op (ax ⊗ₜ by₀)
    have htmul := PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul
      (M₁ := F.obj pbM) (M₂ := F.obj pbN) (homOfLE hV).op ax by₀
    have hxy :
        g.pullbackSectionsLE M U V hV x ⊗ₜ g.pullbackSectionsLE N U V hV y =
          pbM.presheaf.map (homOfLE hV).op ax ⊗ₜ pbN.presheaf.map (homOfLE hV).op by₀ :=
      congrArg₂ (fun (p : Γ(pbM, V)) (q : Γ(pbN, V)) => p ⊗ₜ[Γ(Y, V)] q) hx hy
    refine Eq.trans ?_ ((congrArg
      (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) pbM pbN) hxy).symm)
    change (F.obj (pbM ⊗ pbN)).map (homOfLE hV).op t₁ =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor V) pbM pbN
        ((F.obj pbM).map (homOfLE hV).op ax ⊗ₜ (F.obj pbN).map (homOfLE hV).op by₀)
    refine Eq.trans
      (congrArg ((F.obj (pbM ⊗ pbN)).map (homOfLE hV).op) (hμelem (g ⁻¹ᵁ U) ax by₀)) ?_
    refine Eq.trans hnat.symm ?_
    refine Eq.trans
      (congrArg ((Functor.LaxMonoidal.μ F pbM pbN).app (Opposite.op V)) htmul) ?_
    exact (hμelem V ((F.obj pbM).map (homOfLE hV).op ax)
      ((F.obj pbN).map (homOfLE hV).op by₀)).symm
  exact h3.trans hlast

end HodgeAtoms
