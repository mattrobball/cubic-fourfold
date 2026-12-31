module
public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

public section
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack

/-- Compare a cone to the last term of a short exact sequence via a homotopy
square. The shifted summand maps by the specified homotopy followed by the
quotient, so its sign and value on sections are fixed. -/
theorem exists_coneHomotopyQuotient {E : Type*} [Category* E] [Abelian E]
    {X Y Z : CochainComplex E ℤ} {S : ShortComplex (CochainComplex E ℤ)}
    (hS : S.ShortExact) (v : X ⟶ Y) (a : X ⟶ S.X₁) (b : Y ⟶ S.X₂)
    (r : S.X₃ ⟶ Z) [QuasiIso a] [QuasiIso b] [QuasiIso r]
    (H : Homotopy (v ≫ b) (a ≫ S.f)) :
    ∃ t : mappingCone v ⟶ Z, QuasiIso t ∧
      inr v ≫ t = b ≫ S.g ≫ r ∧
      ∀ (i j : ℤ) (h : i + (-1) = j),
        (inl v).v i j h ≫ t.f j = H.hom i j ≫ S.g.f j ≫ r.f j := by
  have := quasiIso_descShortComplex hS
  refine ⟨mapOfHomotopy H ≫ descShortComplex S ≫ r, inferInstance, ?_, ?_⟩
  · rw [triangleMapOfHomotopy_comm₂_assoc, inr_descShortComplex_assoc]
  · intro i j h
    simp only [HomologicalComplex.comp_f, inl_v_mapOfHomotopy_f_assoc,
      Preadditive.add_comp, Category.assoc, inl_v_descShortComplex_f_assoc, zero_comp, comp_zero,
      zero_add, inr_f_descShortComplex_f_assoc]

end HodgeAtoms.Stack
