module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

universe u v w

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- In a derived category, if a morphism is invertible on `H⁰` and surjective on `H⁻¹`,
then so is its composite with the projection to the truncation `τ^{≥−1}`, which is
invertible on both. -/
theorem isIso_epi_homology_comp_truncGEπ
    {E M : DerivedCategory A} (full : E ⟶ M)
    (trunc : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj M)
    (h : trunc = full ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app M)
    (hfull : IsIso ((DerivedCategory.homologyFunctor A 0).map full) ∧
      Epi ((DerivedCategory.homologyFunctor A (-1)).map full)) :
    IsIso ((DerivedCategory.homologyFunctor A 0).map trunc) ∧
      Epi ((DerivedCategory.homologyFunctor A (-1)).map trunc) := by
  subst h
  rw [Functor.map_comp, Functor.map_comp]
  haveI h0 : IsIso ((DerivedCategory.homologyFunctor A 0).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ (by omega)
  haveI hm1 : IsIso ((DerivedCategory.homologyFunctor A (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app M)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ (by omega)
  exact ⟨IsIso.comp_isIso' hfull.1 h0, epi_comp' hfull.2 (IsIso.epi_of_iso _)⟩

end HodgeAtoms
