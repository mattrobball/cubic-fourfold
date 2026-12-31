module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale

/-! # Restriction of evaluation maps along a square

A general lemma in closed monoidal categories: how a map into a dual, given by an evaluation map, is
carried by a monoidal functor when the evaluation maps on both sides are compared. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- Precomposition with a composite, on values in the unit. -/
private theorem pre_app_unit_comp {D : Type*} [Category* D] [MonoidalCategory D]
    [MonoidalClosed D] {X Y Z : D} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (pre (a ≫ b)).app (𝟙_ D) = (pre b).app (𝟙_ D) ≫ (pre a).app (𝟙_ D) := by
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]

/-- Let a monoidal functor `L` carry the evaluation map `e` to the evaluation map `e₁`, up to the
comparison maps `cM₁` and `cY`, and let `e₁` and `e₂` correspond under a map `β` of the objects which
are dualized. Then `L` carries the map into the dual of `X` given by `e` to the one given by `e₂`. -/
theorem map_evaluation_square {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D] (L : C ⥤ D) [L.Monoidal]
    {M₀ M₁ X Y : C} {M₀' M₁' N₀ N₁ N₂ Y₁ Y₂ X₂ : D}
    {γ : M₀ ⟶ M₁} {e : M₁ ⟶ (ihom Y).obj (𝟙_ C)} {c : X ⟶ Y}
    {cM₀ : L.obj M₀ ⟶ M₀'} {cM₁ : L.obj M₁ ⟶ M₁'} {cY : L.obj Y ⟶ Y₁}
    {γ' : M₀' ⟶ M₁'} (hγ : L.map γ ≫ cM₁ = cM₀ ≫ γ')
    {γ₁ : M₁' ⟶ N₁} {e₁ : N₁ ⟶ (ihom Y₁).obj (𝟙_ D)}
    (hS : L.map e ≫ monoidalInternalDualComparison L Y =
      cM₁ ≫ γ₁ ≫ e₁ ≫ (pre cY).app (𝟙_ D))
    {χ : M₀' ⟶ N₀} {γ₂ : N₀ ⟶ N₂} {δ : N₂ ⟶ N₁} (hχ : γ' ≫ γ₁ = χ ≫ γ₂ ≫ δ)
    {β : Y₁ ⟶ Y₂} {e₂ : N₂ ⟶ (ihom Y₂).obj (𝟙_ D)} (hβ : δ ≫ e₁ = e₂ ≫ (pre β).app (𝟙_ D))
    {c₂ : X₂ ⟶ Y₂} {b : L.obj X ⟶ X₂} (hb : L.map c ≫ cY ≫ β = b ≫ c₂) :
    L.map (γ ≫ e ≫ (pre c).app (𝟙_ C)) ≫ monoidalInternalDualComparison L X =
      cM₀ ≫ χ ≫ (γ₂ ≫ e₂ ≫ (pre c₂).app (𝟙_ D)) ≫ (pre b).app (𝟙_ D) := by
  have h₁ : L.map ((pre c).app (𝟙_ C)) ≫ monoidalInternalDualComparison L X =
      monoidalInternalDualComparison L Y ≫ (pre (L.map c)).app (𝟙_ D) :=
    (monoidalInternalDualComparison_naturality L c).symm
  have h₂ : (pre β).app (𝟙_ D) ≫ (pre cY).app (𝟙_ D) ≫ (pre (L.map c)).app (𝟙_ D) =
      (pre c₂).app (𝟙_ D) ≫ (pre b).app (𝟙_ D) := by
    rw [← pre_app_unit_comp, ← pre_app_unit_comp, ← pre_app_unit_comp, Category.assoc, hb]
  rw [L.map_comp, L.map_comp, Category.assoc, Category.assoc, h₁, reassoc_of% hS,
    reassoc_of% hγ, reassoc_of% hχ, reassoc_of% hβ, h₂]
  simp only [Category.assoc]

end HodgeAtoms
