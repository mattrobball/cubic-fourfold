module

public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs

public meta import HodgeAtoms.Blueprint.Attr

public import Hironaka.Scheme.Modules.IdealSheafFinite
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.LineBundle.Dual

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed
open scoped AlgebraicGeometry

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible"]
theorem «ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible»
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartierIdeal I) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X I.toModules := by
  -- Near each point `I` is generated on an affine open `U` by a non-zero-divisor `g`, so
  -- `r ↦ r * g` identifies `Γ(X, U)` with `I(U)`; on `Spec Γ(X, U) ≅ U` the restriction of
  -- `I.toModules` is the sheaf associated to `I(U)`, hence isomorphic to the structure sheaf.
  choose U hxU g hg hUg using hI
  refine TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
    ⟨X, fun x => (U x).1, ?_, fun x => ?_⟩
  · refine TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ => ?_)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩
  · have hU : IsAffineOpen (U x).1 := (U x).2
    let R := Γ(X, (U x).1)
    let F := I.toModules.restrict hU.fromSpec
    have hinj : Function.Injective (LinearMap.toSpanSingleton R R (g x)) := by
      intro a b hab
      have h1 : (a - b) * g x = 0 := by
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hab
        rw [sub_mul, hab, sub_self]
      exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp (hg x)) _ h1)
    let φ₀ : R ≃ₗ[R] I.ideal (U x) :=
      LinearEquiv.ofInjective _ hinj ≪≫ₗ LinearEquiv.ofEq _ _
        (by rw [hUg x, ← LinearMap.span_singleton_eq_range])
    let φ : R ≃ₗ[R] Γ(F, ⊤) :=
      φ₀ ≪≫ₗ (I.toModulesSectionsEquiv (U x)).symm ≪≫ₗ I.toModules.topSectionsEquiv hU
    have hiso : IsIso F.fromTildeΓ := I.isIso_fromTildeΓ_toModules hU
    let e : SheafOfModules.unit (Spec R).ringCatSheaf ≅ F :=
      (tilde.functor R).mapIso (LinearEquiv.toModuleIso φ) ≪≫ @asIso _ _ _ _ F.fromTildeΓ hiso
    exact ⟨(Scheme.Modules.restrictUnitIso hU.isoSpec.hom).symm ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫ I.toModules.restrictιIso hU⟩


end HodgeAtoms
