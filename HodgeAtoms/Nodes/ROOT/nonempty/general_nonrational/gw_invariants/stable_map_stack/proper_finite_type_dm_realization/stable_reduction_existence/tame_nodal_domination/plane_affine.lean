module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- If `A → N` is integral, `N` is integrally closed in `L`, and `Spec N → S` is at worst
nodal, then the normalization of `Spec A` in `Spec L` followed by `Spec A → S` is at worst
nodal. -/
theorem atWorstNodal_fromNormalization_of_isIntegrallyClosedIn {A N L : Type u} [CommRing A]
    [CommRing N] [CommRing L]
    [Algebra A N] [Algebra N L] [Algebra A L] [IsScalarTower A N L] [Algebra.IsIntegral A N]
    [IsIntegrallyClosedIn N L]
    {S : Scheme.{u}} (g : Spec (.of A) ⟶ S)
    (hN : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      (Spec.map (CommRingCat.ofHom (algebraMap A N)) ≫ g)) :
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne
      ((Spec.map (CommRingCat.ofHom (algebraMap A L))).fromNormalization ≫ g) := by
  classical
  let f : Spec (.of L) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A L))
  let f₁ : Spec (.of L) ⟶ Spec (.of N) :=
    Spec.map (CommRingCat.ofHom (algebraMap N L))
  let f₂ : Spec (.of N) ⟶ Spec (.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A N))
  have H : f = f₁ ≫ f₂ := by
    dsimp only [f, f₁, f₂]
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact IsScalarTower.algebraMap_apply A N L a
  have hRHS : Function.Injective (algebraMap N L) ∧
      ∀ b : L, IsIntegral A b → b ∈ Set.range (algebraMap N L) := by
    refine ⟨(isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn N L)).1, ?_⟩
    intro b hb
    obtain ⟨c, hc⟩ :=
      (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn N L)).2
        (hb.tower_top (A := N))
    exact ⟨c, hc⟩
  have hδ : IsIso (f.normalizationDesc f₁ f₂ H) := by
    have h := (TauCeti.AlgebraicGeometry.isIso_normalizationDesc_spec_iff
      (A := A) (B := L) (C := N)).mpr hRHS
    -- align the two presentations of the same comparison map
    simpa only [f, f₁, f₂] using h
  haveI : IsIso (f.normalizationDesc f₁ f₂ H) := hδ
  haveI : Etale (f.normalizationDesc f₁ f₂ H) := inferInstance
  rw [← Scheme.Hom.normalizationDesc_comp f f₁ f₂ H]
  rw [Category.assoc]
  exact hN.comp_of_etale (f.normalizationDesc f₁ f₂ H)

end HodgeAtoms.Stack
