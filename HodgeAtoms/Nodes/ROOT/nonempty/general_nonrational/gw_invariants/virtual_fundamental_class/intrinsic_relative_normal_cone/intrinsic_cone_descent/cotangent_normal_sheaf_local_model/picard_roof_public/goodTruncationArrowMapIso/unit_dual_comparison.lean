module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Adjunction.Unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_generic

/-!
# The duals formed with two closed structures

The comparison of the duals formed with two closed structures on the same monoidal category is
compatible with the maps of duals.
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

/-- A commutative square followed by a map. -/
private theorem square_comp {D : Type*} [Category* D] {a b c d e : D} {m : a ⟶ b} {u : b ⟶ c} {v : c ⟶ d}
    {u' : a ⟶ e} {k : e ⟶ c} {t : e ⟶ d} (h : m ≫ u = u' ≫ k) (ht : t = k ≫ v) :
    m ≫ u ≫ v = u' ≫ t := by
  rw [ht, ← Category.assoc, h, Category.assoc]

/-- Let `F` be a functor to a monoidal category with two closed structures, and let `e : B ⟶ A` and
`φ : A ⟶ L` be maps. The map of duals for the first structure given by `φ`, followed by the comparison
of the two duals and by the map of duals for the second structure given by `e`, is the comparison of the
two duals followed by the map of duals for the second structure given by `e ≫ φ`. -/
theorem unitDualComparison_natural {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C]
    (c₁ c₂ : MonoidalClosed C) (F : E ⥤ C) {A B L : E} (e : B ⟶ A) (φ : A ⟶ L) :
    (F.op ⋙ (@MonoidalClosed.internalHom C _ _ c₁).flip.obj (𝟙_ C)).map φ.op ≫
        (((@ihom.adjunction C _ _ (F.obj A) (c₁.closed _)).rightAdjointUniq
          (@ihom.adjunction C _ _ (F.obj A) (c₂.closed _))).app (𝟙_ C)).hom ≫
          (F.op ⋙ (@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).map e.op =
      (((@ihom.adjunction C _ _ (F.obj L) (c₁.closed _)).rightAdjointUniq
          (@ihom.adjunction C _ _ (F.obj L) (c₂.closed _))).app (𝟙_ C)).hom ≫
        (F.op ⋙ (@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).map (e ≫ φ).op := by
  have h : (F.op ⋙ (@MonoidalClosed.internalHom C _ _ c₁).flip.obj (𝟙_ C)).map φ.op ≫
        (((@ihom.adjunction C _ _ (F.obj A) (c₁.closed _)).rightAdjointUniq
          (@ihom.adjunction C _ _ (F.obj A) (c₂.closed _))).app (𝟙_ C)).hom =
      (((@ihom.adjunction C _ _ (F.obj L) (c₁.closed _)).rightAdjointUniq
          (@ihom.adjunction C _ _ (F.obj L) (c₂.closed _))).app (𝟙_ C)).hom ≫
        (F.op ⋙ (@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).map φ.op :=
    bridge_abs (F.map φ)
      ((@ihom.ev C _ _ (F.obj L) (c₁.closed _)).app (𝟙_ C))
      ((@ihom.ev C _ _ (F.obj A) (c₁.closed _)).app (𝟙_ C))
      ((@ihom.ev C _ _ (F.obj L) (c₂.closed _)).app (𝟙_ C))
      ((@ihom.ev C _ _ (F.obj A) (c₂.closed _)).app (𝟙_ C)) _ _ _ _
      (fun u v h => @ihom_ext C _ _ c₂ _ _ _ u v h)
      (@MonoidalClosed.id_tensor_pre_app_comp_ev C _ _ _ _ (c₁.closed _) (c₁.closed _) (F.map φ) (𝟙_ C))
      (@MonoidalClosed.id_tensor_pre_app_comp_ev C _ _ _ _ (c₂.closed _) (c₂.closed _) (F.map φ) (𝟙_ C))
      (Adjunction.rightAdjointUniq_hom_app_counit
        (@ihom.adjunction C _ _ (F.obj L) (c₁.closed _)) (@ihom.adjunction C _ _ (F.obj L) (c₂.closed _))
        (𝟙_ C))
      (Adjunction.rightAdjointUniq_hom_app_counit
        (@ihom.adjunction C _ _ (F.obj A) (c₁.closed _)) (@ihom.adjunction C _ _ (F.obj A) (c₂.closed _))
        (𝟙_ C))
  exact square_comp h ((F.op ⋙ (@MonoidalClosed.internalHom C _ _ c₂).flip.obj (𝟙_ C)).map_comp φ.op e.op)

end HodgeAtoms.Stack
