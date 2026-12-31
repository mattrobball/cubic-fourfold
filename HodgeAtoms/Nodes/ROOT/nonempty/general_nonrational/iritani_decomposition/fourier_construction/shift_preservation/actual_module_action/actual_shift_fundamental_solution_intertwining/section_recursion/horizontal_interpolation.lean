module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public noncomputable section
open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- On a curve over a base, sections separating two marks allow arbitrary
simultaneous functional values at the two marks. -/
theorem seidelHorizontalInterpolation {S C : Scheme.{0}} (p : C ⟶ S)
    (z : Fin 2 → (S ⟶ C)) (hz : ∀ j, z j ≫ p = 𝟙 _)
    (M : C.Modules)
    (sep : ∀ j, ∃ a : M ⟶ 𝟙_ C.Modules, IsIso ((pullback (z j)).map a) ∧
      ∀ m, m ≠ j → (pullback (z m)).map a = 0)
    (φ : ∀ j, (pullback (z j)).obj M ⟶ 𝟙_ S.Modules) :
    ∃ y : M ⟶ 𝟙_ C.Modules, ∀ m, (pullback (z m)).map y ≫
      (pullbackObjUnitIso (z m)).hom = φ m := by
  have hu (a : 𝟙_ S.Modules ⟶ 𝟙_ S.Modules) :
      ∃ b : 𝟙_ C.Modules ⟶ 𝟙_ C.Modules, ∀ m,
      (pullback (z m)).map b ≫ (pullbackObjUnitIso (z m)).hom =
        (pullbackObjUnitIso (z m)).hom ≫ a := by
    let r : Γ(S, ⊤) := unitHomEquivTop _ a
    have ha : a = globalSectionsSmul _ r := by
      apply (unitHomEquivTop _).injective
      refine Eq.symm ((unitHomEquivTop_apply (𝟙_ S.Modules) (globalSectionsSmul (𝟙_ S.Modules) r)).trans ?_)
      exact ((globalSectionsSmul_app_top_apply (𝟙_ S.Modules) r (show Γ(S, ⊤) from 1)).trans
        (mul_one r))
    refine ⟨globalSectionsSmul _ (p.appTop r), fun m => ?_⟩
    have he : (z m).appTop (p.appTop r) = r := by
      change (z m ≫ p).appTop r = r
      rw [hz]
      rfl
    rw [pullback_map_globalSectionsSmul, he, globalSectionsSmul_naturality, ha]
  choose a ha hz' using sep
  choose b hb using fun j => hu ((pullbackObjUnitIso (z j)).inv ≫
    inv ((pullback (z j)).map (a j)) ≫ φ j)
  refine ⟨∑ j, a j ≫ b j, fun m => ?_⟩
  rw [Functor.map_sum, Preadditive.sum_comp, Finset.sum_eq_single_of_mem m (Finset.mem_univ m)]
  · rw [Functor.map_comp, Category.assoc, hb, Iso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  · intro j _ hj
    rw [Functor.map_comp, hz' j m (Ne.symm hj), Limits.zero_comp, Limits.zero_comp]

end HodgeAtoms
