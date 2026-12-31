module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.HomExt
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A square between two reference maps remains commutative after translating
them by corrections that agree on their common inverse images. -/
theorem markedLift_map_of_corrections {Y Y' T T' : Scheme.{u}}
    (g t : T ⟶ Y) (g' t' : T' ⟶ Y') (w : T' ⟶ T) (φ : Y' ⟶ Y)
    (hg : w ≫ g = g' ≫ φ)
    (ht : ∀ y : T, t y = g y) (ht' : ∀ y : T', t' y = g' y)
    (h : ∀ (V : Y.Opens) (x : Γ(Y, V)),
      ∃ (s : Γ(T, g ⁻¹ᵁ V)) (s' : Γ(T', g' ⁻¹ᵁ (φ ⁻¹ᵁ V)))
        (e : g ⁻¹ᵁ V ≤ t ⁻¹ᵁ V) (e' : g' ⁻¹ᵁ (φ ⁻¹ᵁ V) ≤ t' ⁻¹ᵁ (φ ⁻¹ᵁ V)),
        t.appLE V _ e x = g.app V x + s ∧
        t'.appLE (φ ⁻¹ᵁ V) _ e' (φ.app V x) = g'.app _ (φ.app V x) + s' ∧
        ∃ (W : T'.Opens) (_ : (w ≫ g) ⁻¹ᵁ V ≤ W)
          (hw : W ≤ w ⁻¹ᵁ (g ⁻¹ᵁ V)) (hw' : W ≤ g' ⁻¹ᵁ (φ ⁻¹ᵁ V)),
          w.appLE _ _ hw s = T'.presheaf.map (homOfLE hw').op s') :
    t' ≫ φ = w ≫ t := by
  have hb : (t' ≫ φ).base = (w ≫ t).base := by
    ext y
    change φ (t' y) = t (w y)
    rw [ht', ht]
    exact congrArg (fun m : T' ⟶ Y => m y) hg.symm
  refine Scheme.Hom.ext_of_appLE_eq_appLE hb ?_
  intro V O eo eo' x
  obtain ⟨s, s', e, e', hv, hv', W, hW, hw, hw', hs⟩ := h V x
  have ho : O ≤ W := by
    apply le_trans _ hW
    intro y hy
    change g (w y) ∈ V
    rw [← ht]
    exact eo' hy
  have h₁ : W ≤ (t' ≫ φ) ⁻¹ᵁ V := hw'.trans e'
  have h₂ : W ≤ (w ≫ t) ⁻¹ᵁ V := hw.trans (w.preimage_mono e)
  have H : (t' ≫ φ).appLE V W h₁ x = (w ≫ t).appLE V W h₂ x := by
    have a : (w ≫ t).appLE V W h₂ x = w.appLE _ W hw (t.appLE V _ e x) := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    have b : (t' ≫ φ).appLE V W h₁ x =
        T'.presheaf.map (homOfLE hw').op (t'.appLE _ _ e' (φ.app V x)) := by
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map, ← φ.appLE_eq_app,
        ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rw [a, b, hv, hv', map_add, map_add, hs]
    congr 1
    have h₀ : (w ≫ g).appLE V W hw x = w.appLE _ W hw (g.app V x) := by
      rw [← g.appLE_eq_app, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rw [← h₀]
    exact congrArg (fun m => m x)
      (Stacks.AlgebraicGeometry.appLE_eq_appLE_of_eq hg.symm V W hw' hw)
  have hh := congrArg (T'.presheaf.map (homOfLE ho).op) H
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.appLE_map] at hh
  exact hh

end HodgeAtoms.Stack
