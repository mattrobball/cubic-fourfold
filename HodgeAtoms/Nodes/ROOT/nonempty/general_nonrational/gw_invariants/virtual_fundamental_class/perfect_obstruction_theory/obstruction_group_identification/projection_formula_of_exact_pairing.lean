module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import StacksFrontier.CategoryTheory.Monoidal.RigidProjectionFormula
public import StacksFrontier.AlgebraicGeometry.Duality.ParametrizedAdjointUniqueness
public import StacksFrontier.CategoryTheory.Monoidal.RigidAdjunction
public import StacksFrontier.CategoryTheory.Monoidal.InternalHomDual
import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe u v

/-- For a strong monoidal functor `L : C ⥤ D` with right adjoint `R` and a left dual `E'` of
`E` in `C`, the canonical finite-locally-free projection morphism
`R(M) ⊗ E ⟶ R(M ⊗ L E)` is the inverse of the component of the right-adjoint projection
isomorphism `tensorRightProjectionIso`, hence it is an isomorphism. -/
theorem finiteLocallyFreeProjectionFormula_eq_inv_tensorRightProjectionIso
    {C : Type u} {D : Type v} [Category.{u} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.Monoidal] (R : D ⥤ C) (adj : L ⊣ R) (M : D) (E E' : C)
    [ExactPairing E' E] :
    HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M E =
      (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj E E').inv.app M := by
  letI : ExactPairing (L.obj E') (L.obj E) := Stacks.CategoryTheory.ExactPairing.map L E' E
  apply (adj.homEquiv (R.obj M ⊗ E) (M ⊗ L.obj E)).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply,
    HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula_transpose]
  have hg : (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj E E').inv.app M =
      adj.homEquiv (R.obj M ⊗ E) (M ⊗ L.obj E)
        ((tensorRightAdjunction (L.obj E') (L.obj E)).homEquiv
          (L.obj (R.obj M ⊗ E)) M
          ((((tensorRightAdjunction E' E).comp adj).ofNatIsoLeft
            (Stacks.CategoryTheory.Adjunction.tensorRightCompIso L E')).counit.app M :
            (tensorRight (L.obj E')).obj (L.obj (R.obj M ⊗ E)) ⟶ M)) := by
    simp only [Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso,
      CategoryTheory.Adjunction.rightAdjointUniq_inv_app,
      Stacks.Duality.rightAdjointUniq_hom_app_eq,
      CategoryTheory.Adjunction.comp_homEquiv, Equiv.trans_apply]
    rfl
  rw [hg, ← Adjunction.homEquiv_symm_apply, Equiv.symm_apply_apply,
    Stacks.CategoryTheory.tensorRightAdjunction_homEquiv]
  apply (tensorRightHomEquiv (L.obj (R.obj M ⊗ E)) (L.obj E') (L.obj E) M).symm.injective
  have hpre : (ρ_ (R.obj M ⊗ E)).inv ≫ (α_ (R.obj M) E (𝟙_ C)).hom ≫
        R.obj M ◁ E ◁ η_ E' E ≫ (α_ (R.obj M) E (E' ⊗ E)).inv ≫
        (α_ (R.obj M ⊗ E) E' E).inv ≫ ((α_ (R.obj M) E E').hom ▷ E) ≫
        (α_ (R.obj M) (E ⊗ E') E).hom ≫ R.obj M ◁ ε_ E' E ▷ E ≫
        (α_ (R.obj M) (𝟙_ C) E).inv ≫ ((ρ_ (R.obj M)).hom ▷ E) = 𝟙 _ := by
    calc (ρ_ (R.obj M ⊗ E)).inv ≫ (α_ (R.obj M) E (𝟙_ C)).hom ≫
          R.obj M ◁ E ◁ η_ E' E ≫ (α_ (R.obj M) E (E' ⊗ E)).inv ≫
          (α_ (R.obj M ⊗ E) E' E).inv ≫ ((α_ (R.obj M) E E').hom ▷ E) ≫
          (α_ (R.obj M) (E ⊗ E') E).hom ≫ R.obj M ◁ ε_ E' E ▷ E ≫
          (α_ (R.obj M) (𝟙_ C) E).inv ≫ ((ρ_ (R.obj M)).hom ▷ E)
        = (ρ_ (R.obj M ⊗ E)).inv ≫ (α_ (R.obj M) E (𝟙_ C)).hom ≫
          R.obj M ◁ (E ◁ η_ E' E ≫ (α_ E E' E).inv ≫ ε_ E' E ▷ E) ≫
          (α_ (R.obj M) (𝟙_ C) E).inv ≫ ((ρ_ (R.obj M)).hom ▷ E) := by monoidal
      _ = (ρ_ (R.obj M ⊗ E)).inv ≫ (α_ (R.obj M) E (𝟙_ C)).hom ≫
          R.obj M ◁ ((ρ_ E).hom ≫ (λ_ E).inv) ≫
          (α_ (R.obj M) (𝟙_ C) E).inv ≫ ((ρ_ (R.obj M)).hom ▷ E) := by
          rw [CategoryTheory.ExactPairing.coevaluation_evaluation]
      _ = 𝟙 _ := by monoidal
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk]
  simp [CategoryTheory.Adjunction.ofNatIsoLeft_counit,
    CategoryTheory.Adjunction.comp_counit_app,
    Stacks.CategoryTheory.tensorRightAdjunction_counit_app,
    Stacks.CategoryTheory.Adjunction.tensorRightCompIso,
    Stacks.CategoryTheory.ExactPairing.map_evaluation,
    Stacks.CategoryTheory.ExactPairing.map_coevaluation]
  simp only [← CategoryTheory.Category.assoc,
    ← CategoryTheory.MonoidalCategory.comp_whiskerRight,
    ← CategoryTheory.Functor.map_comp]
  simp only [CategoryTheory.Category.assoc, hpre, CategoryTheory.Functor.map_id,
    CategoryTheory.Category.id_comp]

/-- The canonical projection morphism for a left dual coefficient is an isomorphism. -/
theorem isIso_finiteLocallyFreeProjectionFormula_of_exactPairing
    {C : Type u} {D : Type v} [Category.{u} C] [Category.{v} D]
    [MonoidalCategory C] [MonoidalCategory D]
    (L : C ⥤ D) [L.Monoidal] (R : D ⥤ C) (adj : L ⊣ R) (M : D) (E E' : C)
    [ExactPairing E' E] :
    IsIso (HodgeAtoms.Nodes.Concepts.finiteLocallyFreeProjectionFormula L R adj M E) := by
  rw [finiteLocallyFreeProjectionFormula_eq_inv_tensorRightProjectionIso L R adj M E E']
  infer_instance

end HodgeAtoms.Stack
