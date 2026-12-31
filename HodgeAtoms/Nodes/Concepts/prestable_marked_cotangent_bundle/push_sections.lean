module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.AlgebraicGeometry.ModuleLimits.AffineHomQcohSource

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- For a square over an affine scheme, compatibility of two function-valued
maps on global sections implies compatibility on every open. -/
theorem affinePushforwardSection_ext {R : CommRingCat.{u}} {X T T' : Scheme.{u}}
    (r : T ⟶ Spec R) (r' : T' ⟶ X) (f : X ⟶ Spec R) (w : T' ⟶ T)
    (hw : w ≫ r = r' ≫ f)
    (M : (Spec R).Modules) [M.IsQuasicoherent] (M' : X.Modules)
    (u : (Scheme.Modules.pullback f).obj M ⟶ M')
    (D : M ⟶ (pushforward r).obj (𝟙_ T.Modules))
    (D' : M' ⟶ (pushforward r').obj (𝟙_ T'.Modules))
    (htop : ∀ s : Γ(M, ⊤), w.app ⊤ (D.app ⊤ s) =
      D'.app ⊤ (u.app ⊤ (f.pullbackSections M ⊤ s))) :
    ∀ (U : (Spec R).Opens) (s : Γ(M, U)) (h : r' ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ w ⁻¹ᵁ (r ⁻¹ᵁ U)),
      w.appLE (r ⁻¹ᵁ U) _ h (D.app U s) =
        D'.app (f ⁻¹ᵁ U) (u.app _ (f.pullbackSections M U s)) := by
  have transport (p q : T' ⟶ Spec R) (hp : p = q) :
      ∃ b : (pushforward p).obj (𝟙_ T'.Modules) ⟶ (pushforward q).obj (𝟙_ T'.Modules),
        ∀ (U : (Spec R).Opens) (s : Γ(T', p ⁻¹ᵁ U)) (h : q ⁻¹ᵁ U ≤ p ⁻¹ᵁ U),
          b.app U s = T'.presheaf.map (homOfLE h).op s := by
    subst q
    refine ⟨𝟙 _, fun U s h => ?_⟩
    change s = T'.presheaf.map (𝟙 (op (p ⁻¹ᵁ U))) s
    exact (congrArg (fun l => l s) (T'.presheaf.map_id _)).symm
  obtain ⟨b, hb⟩ := transport _ _ hw
  let g : 𝟙_ T.Modules ⟶ (pushforward w).obj (𝟙_ T'.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit w.toRingCatSheafHom
  let A := D ≫ (pushforward r).map g ≫ (pushforwardComp w r).hom.app _ ≫ b
  let B := (pullbackPushforwardAdjunction f).unit.app M ≫
    (pushforward f).map (u ≫ D') ≫ (pushforwardComp r' f).hom.app _
  have ha (U : (Spec R).Opens) (s : Γ(M, U)) (h : r' ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ w ⁻¹ᵁ (r ⁻¹ᵁ U)) :
      A.app U s = w.appLE (r ⁻¹ᵁ U) _ h (D.app U s) :=
    hb U (w.app (r ⁻¹ᵁ U) (D.app U s)) h
  have hb' (U : (Spec R).Opens) (s : Γ(M, U)) :
      B.app U s = D'.app (f ⁻¹ᵁ U) (u.app _ (f.pullbackSections M U s)) := by
    rw [Scheme.Hom.pullbackSections_apply]
    rfl
  have he : A = B := by
    apply Stacks.AlgebraicGeometry.ModuleLimits.moduleSpec_hom_ext_app_top_of_isQuasicoherent_source
    intro s
    refine (ha ⊤ s le_rfl).trans (Eq.trans ?_ (hb' ⊤ s).symm)
    have H := htop s
    rw [← w.appLE_eq_app] at H
    exact H
  intro U s h
  exact (ha U s h).symm.trans ((congrArg (fun l => l.app U s) he).trans (hb' U s))

end HodgeAtoms.Stack
