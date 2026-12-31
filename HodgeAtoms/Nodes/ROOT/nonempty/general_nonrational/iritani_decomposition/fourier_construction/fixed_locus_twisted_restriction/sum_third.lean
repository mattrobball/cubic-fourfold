module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.third_homology

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms

/-- Two maps to a distinguished triangle, given on the first two objects, extend to one map from
the direct sum of the third objects, with control of its homology in degrees zero and minus one. -/
theorem bigJFixed_sum_third {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T₁ T₂ U : Triangle (DerivedCategory C)} (h₁ : T₁ ∈ distTriang _) (h₂ : T₂ ∈ distTriang _)
    (hu : U ∈ distTriang _) (x : T₁.obj₁ ⟶ U.obj₁) (y : T₂.obj₁ ⟶ U.obj₁)
    (z : T₁.obj₂ ⟶ U.obj₂) (w : T₂.obj₂ ⟶ U.obj₂)
    (hx : T₁.mor₁ ≫ z = x ≫ U.mor₁) (hy : T₂.mor₁ ≫ w = y ≫ U.mor₁)
    (a₀ : IsIso ((homologyFunctor C 0).map (biprod.desc x y)))
    (b₀ : IsIso ((homologyFunctor C 0).map (biprod.desc z w)))
    (b₁ : Epi ((homologyFunctor C (-1)).map (biprod.desc z w)))
    (za : IsZero ((homologyFunctor C 1).obj (T₁.obj₁ ⊞ T₂.obj₁)))
    (zb : IsZero ((homologyFunctor C 1).obj U.obj₁)) :
    ∃ j : T₁.obj₃ ⊞ T₂.obj₃ ⟶ U.obj₃,
      biprod.map T₁.mor₂ T₂.mor₂ ≫ j = biprod.desc z w ≫ U.mor₂ ∧
      IsIso ((homologyFunctor C 0).map j) ∧ Epi ((homologyFunctor C (-1)).map j) := by
  have hs := bigJFixed_sum_triangle h₁ h₂
  have sq : biprod.map T₁.mor₁ T₂.mor₁ ≫ biprod.desc z w = biprod.desc x y ≫ U.mor₁ := by
    apply biprod.hom_ext' <;> simp [hx, hy]
  obtain ⟨j, hj, hj'⟩ := complete_distinguished_triangle_morphism _ _ hs hu
    (biprod.desc x y) (biprod.desc z w) sq
  exact ⟨j, hj, bigJFixed_third_homology hs hu ⟨biprod.desc x y, biprod.desc z w, j, sq, hj, hj'⟩
    a₀ b₀ b₁ za zb⟩

end HodgeAtoms
