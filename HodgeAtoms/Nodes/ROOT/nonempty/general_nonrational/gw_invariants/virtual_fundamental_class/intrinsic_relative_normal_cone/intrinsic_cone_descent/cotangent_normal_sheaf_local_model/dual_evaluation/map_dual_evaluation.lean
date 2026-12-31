module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale

/-! # Images of evaluation maps under monoidal functors

General lemmas in closed monoidal categories about the comparison of the image of a dual with the
dual of the image, used to compare the signed dual of a complex with its pullback. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
namespace HodgeAtoms

/-- The pairing adjoint to the image of a map into a dual, followed by the comparison of duals. -/
theorem uncurry_map_comp_monoidalInternalDualComparison {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (L : C ⥤ D) [L.Monoidal] {Y M : C} (e : M ⟶ (ihom Y).obj (𝟙_ C)) :
    MonoidalClosed.uncurry (L.map e ≫ monoidalInternalDualComparison L Y) =
      μ L Y M ≫ L.map (MonoidalClosed.uncurry e) ≫ η L := by
  rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    monoidalInternalDualComparison,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, MonoidalClosed.uncurry_eq, L.map_comp,
    Category.assoc]

/-- The pairing adjoint to a map into a dual followed by precomposition. -/
theorem uncurry_comp_pre_app_unit {D : Type*} [Category* D] [MonoidalCategory D]
    [MonoidalClosed D] {Y Y' M M' : D} (cY : Y ⟶ Y') (cM : M ⟶ M')
    (e : M' ⟶ (ihom Y').obj (𝟙_ D)) :
    MonoidalClosed.uncurry (cM ≫ e ≫ (pre cY).app (𝟙_ D)) =
      (cY ⊗ₘ cM) ≫ MonoidalClosed.uncurry e := by
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    id_tensor_pre_app_comp_ev, whisker_exchange_assoc, tensorHom_def', Category.assoc,
    whisker_exchange_assoc]

/-- Transport of an evaluation map along a monoidal functor. The maps `e` and `e'` into the duals
of `Y` and `Y'` are given on resolutions by the pairings `ev` and `ev'`; the comparison `κ` between
the two ways of localizing is monoidal and carries `ev` to `ev'`. Then the image of `e`, followed by
the comparison of duals, is `e'` up to the comparison maps `cY` and `cM`. -/
theorem map_dualEvaluation_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (q : A ⥤ C) [q.Monoidal] (q' : B ⥤ D) [q'.Monoidal] (F : A ⥤ B) [F.Monoidal]
    (L : C ⥤ D) [L.Monoidal] (κ : ∀ x : A, L.obj (q.obj x) ⟶ q'.obj (F.obj x))
    (hκ : ∀ {x y : A} (f : x ⟶ y), L.map (q.map f) ≫ κ y = κ x ≫ q'.map (F.map f))
    (hμ : ∀ x y : A, μ L (q.obj x) (q.obj y) ≫ L.map (μ q x y) ≫ κ (x ⊗ y) =
      (κ x ⊗ₘ κ y) ≫ μ q' (F.obj x) (F.obj y) ≫ q'.map (μ F x y))
    (hη : κ (𝟙_ A) ≫ q'.map (η F) ≫ η q' = L.map (η q) ≫ η L)
    {P₀ D₀ : A} {Y M : C} {Y' M' : D} (a : q.obj P₀ ⟶ Y) (b : q.obj D₀ ⟶ M) [IsIso a] [IsIso b]
    (a' : q'.obj (F.obj P₀) ⟶ Y') (b' : q'.obj (F.obj D₀) ⟶ M')
    (cY : L.obj Y ⟶ Y') (cM : L.obj M ⟶ M')
    (ha : L.map a ≫ cY = κ P₀ ≫ a') (hb : L.map b ≫ cM = κ D₀ ≫ b')
    (ev : P₀ ⊗ D₀ ⟶ 𝟙_ A) (ev' : F.obj P₀ ⊗ F.obj D₀ ⟶ 𝟙_ B)
    (hev : μ F P₀ D₀ ≫ F.map ev ≫ η F = ev')
    (e : M ⟶ (ihom Y).obj (𝟙_ C)) (e' : M' ⟶ (ihom Y').obj (𝟙_ D))
    (he : (a ⊗ₘ b) ≫ MonoidalClosed.uncurry e = μ q P₀ D₀ ≫ q.map ev ≫ η q)
    (he' : (a' ⊗ₘ b') ≫ MonoidalClosed.uncurry e' =
      μ q' (F.obj P₀) (F.obj D₀) ≫ q'.map ev' ≫ η q') :
    L.map e ≫ monoidalInternalDualComparison L Y = cM ≫ e' ≫ (pre cY).app (𝟙_ D) := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_map_comp_monoidalInternalDualComparison, uncurry_comp_pre_app_unit,
    ← cancel_epi (L.map a ⊗ₘ L.map b)]
  have hr : (L.map a ⊗ₘ L.map b) ≫ (cY ⊗ₘ cM) ≫ MonoidalClosed.uncurry e' =
      (κ P₀ ⊗ₘ κ D₀) ≫ μ q' (F.obj P₀) (F.obj D₀) ≫ q'.map ev' ≫ η q' := by
    rw [tensorHom_comp_tensorHom_assoc, ha, hb, ← tensorHom_comp_tensorHom_assoc, he']
  have hm : L.map (q.map ev) ≫ L.map (η q) ≫ η L =
      κ (P₀ ⊗ D₀) ≫ q'.map (F.map ev) ≫ q'.map (η F) ≫ η q' := by
    rw [← hη, reassoc_of% (hκ ev)]
  have hh : L.map (a ⊗ₘ b) ≫ L.map (MonoidalClosed.uncurry e) =
      L.map (μ q P₀ D₀) ≫ L.map (q.map ev) ≫ L.map (η q) := by
    rw [← L.map_comp, he, L.map_comp, L.map_comp]
  rw [hr, Functor.LaxMonoidal.μ_natural_assoc, reassoc_of% hh, hm, reassoc_of% (hμ P₀ D₀), ← hev,
    q'.map_comp, q'.map_comp, Category.assoc, Category.assoc]

/-- The image of a signed evaluation, on one summand of a tensor product of complexes. -/
theorem map_signed_evaluation {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] {P₀ P₁ P₂ D₀ D₁ : C} {D₂ : D} (p : P₀ ⟶ P₁)
    (e : P₁ ⟶ P₂) (d : D₀ ⟶ D₁) (s : D₁ ⟶ (ihom P₂).obj (𝟙_ C)) (t : F.obj D₁ ⟶ D₂)
    (s' : D₂ ⟶ (ihom (F.obj P₂)).obj (𝟙_ D))
    (ht : t ≫ s' = F.map s ≫ monoidalInternalDualComparison F P₂) (n : ℤ) :
    μ F P₀ D₀ ≫ F.map ((p ⊗ₘ d) ≫ (n • ((e ⊗ₘ s) ≫ (ihom.ev P₂).app (𝟙_ C)))) ≫ η F =
      (F.map p ⊗ₘ (F.map d ≫ t)) ≫
        (n • ((F.map e ⊗ₘ s') ≫ (ihom.ev (F.obj P₂)).app (𝟙_ D))) := by
  have h1 : (F.map p ⊗ₘ (F.map d ≫ t)) ≫ (F.map e ⊗ₘ s') =
      (F.map (p ≫ e) ⊗ₘ F.map (d ≫ s)) ≫
        (F.obj P₂ ◁ monoidalInternalDualComparison F P₂) := by
    rw [tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.assoc, ht, F.map_comp, F.map_comp, Category.assoc]
  have h2 : F.obj P₂ ◁ monoidalInternalDualComparison F P₂ ≫ (ihom.ev (F.obj P₂)).app (𝟙_ D) =
      μ F P₂ _ ≫ F.map ((ihom.ev P₂).app (𝟙_ C)) ≫ η F := by
    rw [monoidalInternalDualComparison,
      Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]
  rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul, F.map_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, reassoc_of% h1, h2, tensorHom_comp_tensorHom_assoc, F.map_comp,
    Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc]

/-- The comparison of the image of a dual with the dual of the image commutes with signed
differentials. -/
theorem monoidalInternalDualComparison_signed_comm {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Monoidal] [F.Additive] {P Q : C} (f : P ⟶ Q)
    {X₁ X₂ : C} {Z₁ Z₂ : D} (r₁ : X₁ ≅ (ihom Q).obj (𝟙_ C)) (r₂ : X₂ ≅ (ihom P).obj (𝟙_ C))
    (t₁ : Z₁ ≅ (ihom (F.obj Q)).obj (𝟙_ D)) (t₂ : Z₂ ≅ (ihom (F.obj P)).obj (𝟙_ D)) (n : ℤ)
    (dX : X₁ ⟶ X₂) (dZ : Z₁ ⟶ Z₂) (hX : dX ≫ r₂.hom = n • (r₁.hom ≫ (pre f).app (𝟙_ C)))
    (hZ : dZ ≫ t₂.hom = n • (t₁.hom ≫ (pre (F.map f)).app (𝟙_ D))) :
    (F.map r₁.hom ≫ monoidalInternalDualComparison F Q ≫ t₁.inv) ≫ dZ =
      F.map dX ≫ F.map r₂.hom ≫ monoidalInternalDualComparison F P ≫ t₂.inv := by
  rw [← cancel_mono t₂.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hZ, ← F.map_comp_assoc, hX, F.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, Preadditive.comp_zsmul, Iso.inv_hom_id_assoc,
    monoidalInternalDualComparison_naturality, F.map_comp, Category.assoc]

end HodgeAtoms
