module
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.SingleHomology
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

/-- A map out of the two-term complex which vanishes on its degree zero
term factors through the projection. The factor represents the bottom
component as a class modulo boundaries. -/
theorem exists_conormalRoofProjection {E : Type*} [Category* E] [Abelian E]
    {M G : E} (d : M ⟶ G) {T : CochainComplex E ℤ} :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let S := (single E (ComplexShape.up ℤ) (-1)).obj M
    ∀ (f : double d h ⟶ T) (π : double d h ⟶ S),
      f.f 0 = 0 →
      π.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      ∃ g : S ⟶ T, f = π ≫ g ∧
        (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).inv ≫
            homologyMap g (-1) ≫ T.homologyι (-1) =
          (doubleXIso₀ d h).inv ≫ f.f (-1) ≫ T.pOpcycles (-1) := by
  intro h S f π hf hπ
  let a := (doubleXIso₀ d h).inv ≫ f.f (-1)
  have ha : ∀ k, (ComplexShape.up ℤ).Rel (-1) k → a ≫ T.d (-1) k = 0 := by
    intro k hk
    change -1 + 1 = k at hk
    have : k = 0 := by omega
    rw [this]
    simp only [a, Category.assoc, f.comm, hf, comp_zero]
  let g : S ⟶ T := mkHomFromSingle a ha
  refine ⟨g, from_double_hom_ext ?_ ?_, ?_⟩
  · simp only [g, comp_f, hπ, mkHomFromSingle_f, a, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc]
  · have z : IsZero (S.X 0) := isZero_single_obj_X _ _ _ _ (by decide)
    rw [comp_f, z.eq_of_tgt (π.f 0) 0, zero_comp, hf]
  · rw [homologyι_naturality]
    dsimp only [S]
    rw [singleObjHomologySelfIso_inv_homologyι_assoc, singleObjOpcyclesSelfIso_hom,
      Category.assoc, p_opcyclesMap]
    simp [g, a]
end HodgeAtoms.Stack
