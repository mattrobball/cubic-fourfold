module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.mate_isomorphism_under_equivalence_square

public section

open CategoryTheory

universe u

/-- The mate of an isomorphism of squares whose right-hand functor is an equivalence is an
isomorphism, componentwise. -/
@[blueprint "dm_mate_equiv_app_is_iso_of_equivalence"]
theorem mateEquivAppIsIsoOfIsEquivalence : ∀ {C D₁ D₂ : Type (u + 2)} [Category.{u + 1, u + 2} C]
    [Category.{u + 1, u + 2} D₁] [Category.{u + 1, u + 2} D₂]
    {L₁ : C ⥤ D₁} {R₁ : D₁ ⥤ C} {L₂ : C ⥤ D₂} {R₂ : D₂ ⥤ C} {H : D₁ ⥤ D₂}
    [H.IsEquivalence] (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (θ : TwoSquare (𝟭 C) L₁ L₂ H) [IsIso θ] (x : D₁),
    IsIso ((mateEquiv adj₁ adj₂ θ).app x) := by
  intro C D₁ D₂ _ _ _ L₁ R₁ L₂ R₂ H _ adj₁ adj₂ θ _ x
  have hGu : ∀ A, IsIso ((Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).unit.app A) := fun A => by
    simp only [Adjunction.id_unit, NatTrans.id_app]
    infer_instance
  have hGε : ∀ A, IsIso ((Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).counit.app A) := fun A => by
    simp only [Adjunction.id_counit, NatTrans.id_app]
    infer_instance
  have hHu : ∀ A, IsIso ((H.asEquivalence.toAdjunction).unit.app A) :=
    fun A => NatIso.isIso_app_of_isIso H.asEquivalence.unitIso.hom A
  have hHε : ∀ A, IsIso ((H.asEquivalence.toAdjunction).counit.app A) :=
    fun A => NatIso.isIso_app_of_isIso H.asEquivalence.counitIso.hom A
  have h := HodgeAtoms.SchemeEtaleZariski.mate_isIso_of_equivalence_square
    adj₁ adj₂ Adjunction.id H.asEquivalence.toAdjunction hGu hGε hHu hHε (asIso θ).symm x
  simpa using h
