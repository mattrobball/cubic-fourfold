module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pullback of a unit representing a rational function on a specified open. -/
@[blueprint "chart_unit_on_open"]
theorem chartUnitOnOpen {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    {h : X.functionField} (V : X.Opens) [hVne : Nonempty V] (au : (Γ(X, V))ˣ)
    (hgerm : X.germToFunctionField V au.val = h) :
    ∃ (a : (Γ(V.toScheme, ⊤))ˣ),
      (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] (p : D ⟶ V.toScheme) [IsDominant p],
        D.germToFunctionField ⊤ (p.appTop (a : Γ(V.toScheme, ⊤))) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ V.ι)) h) ∧
      (∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] (p q : D ⟶ V.toScheme)
        [IsDominant p] [IsDominant q] (c : Γ(D, ⊤)),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (q ≫ V.ι)) h =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ V.ι)) h *
            D.germToFunctionField ⊤ c →
        q.appTop (a : Γ(V.toScheme, ⊤)) = p.appTop (a : Γ(V.toScheme, ⊤)) * c) := by
  have : Nonempty V.toScheme := hVne
  have : IsDominant V.ι :=
    AlgebraicGeometry.Opens.isDominant_ι
      (V.isOpen.dense (Set.nonempty_coe_sort.mp hVne))
  have hle : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V :=
    le_of_eq (AlgebraicGeometry.Scheme.Opens.ι_preimage_self V).symm
  let aTop : (Γ(V.toScheme, ⊤))ˣ :=
    au.map (V.ι.appLE V ⊤ hle).hom.toMonoidHom
  have haTop : (aTop : Γ(V.toScheme, ⊤)) =
      V.ι.appLE V ⊤ hle (au : Γ(X, V)) := rfl
  -- The generic germ formula, factored at the open inclusion `V.ι`.
  have hι : V.toScheme.germToFunctionField ⊤ (aTop : Γ(V.toScheme, ⊤)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap V.ι) h := by
    have key := AlgebraicGeometry.Scheme.Hom.appLE_germToFunctionField V.ι V ⊤ hle
    have happ : (V.ι.appLE V ⊤ hle ≫ V.toScheme.germToFunctionField ⊤) (au : Γ(X, V)) =
        (X.germToFunctionField V ≫
          AlgebraicGeometry.Scheme.Hom.functionFieldMap V.ι) (au : Γ(X, V)) := by
      rw [key]
    rw [haTop]
    simpa only [comp_apply, hgerm] using happ
  -- Reuse the formula along any dominant `p : D ⟶ V`.
  have hformula : ∀ {D : Scheme.{u}} [AlgebraicGeometry.IsIntegral D] (p : D ⟶ V.toScheme)
      [IsDominant p],
      D.germToFunctionField ⊤ (p.appTop (aTop : Γ(V.toScheme, ⊤))) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ V.ι)) h := by
    intro D _ p _
    have key := AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap p ⊤
    have happ : (V.toScheme.germToFunctionField ⊤ ≫
          AlgebraicGeometry.Scheme.Hom.functionFieldMap p) (aTop : Γ(V.toScheme, ⊤)) =
        (p.app ⊤ ≫ D.germToFunctionField (p ⁻¹ᵁ ⊤)) (aTop : Γ(V.toScheme, ⊤)) := by
      rw [key]
    have hcomp : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (p ≫ V.ι)) h =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap p)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap V.ι) h) := by
      rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp p V.ι]
      rfl
    rw [hcomp, ← hι]
    exact happ.symm
  refine ⟨aTop, hformula, ?_⟩
  intro D _ p q _ _ c hc
  apply AlgebraicGeometry.Scheme.germToFunctionField_injective (X := D) ⊤
  rw [map_mul, hformula q, hformula p]
  exact hc

end HodgeAtoms.Stack
