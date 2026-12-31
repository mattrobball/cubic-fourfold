module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_third

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace HodgeAtoms

/-- The map from the direct sum of the third objects, when the first objects have no homology in
positive degrees. -/
theorem bigJFixed_sum_third_le {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {T₁ T₂ U : Triangle (DerivedCategory C)} (h₁ : T₁ ∈ distTriang _) (h₂ : T₂ ∈ distTriang _)
    (hu : U ∈ distTriang _) [T₁.obj₁.IsLE 0] [T₂.obj₁.IsLE 0] [U.obj₁.IsLE 0]
    (x : T₁.obj₁ ⟶ U.obj₁) (y : T₂.obj₁ ⟶ U.obj₁) (z : T₁.obj₂ ⟶ U.obj₂) (w : T₂.obj₂ ⟶ U.obj₂)
    (hx : T₁.mor₁ ≫ z = x ≫ U.mor₁) (hy : T₂.mor₁ ≫ w = y ≫ U.mor₁)
    (low : IsIso ((homologyFunctor C 0).map (biprod.desc x y)) ∧
      Epi ((homologyFunctor C (-1)).map (biprod.desc x y)))
    (low' : IsIso ((homologyFunctor C 0).map (biprod.desc z w)) ∧
      Epi ((homologyFunctor C (-1)).map (biprod.desc z w))) :
    ∃ j : T₁.obj₃ ⊞ T₂.obj₃ ⟶ U.obj₃,
      biprod.map T₁.mor₂ T₂.mor₂ ≫ j = biprod.desc z w ≫ U.mor₂ ∧
      IsIso ((homologyFunctor C 0).map j) ∧ Epi ((homologyFunctor C (-1)).map j) := by
  have z₁ : IsZero ((homologyFunctor C 1).obj T₁.obj₁) := isZero_of_isLE _ 0 1 (by decide)
  have z₂ : IsZero ((homologyFunctor C 1).obj T₂.obj₁) := isZero_of_isLE _ 0 1 (by decide)
  have za : IsZero ((homologyFunctor C 1).obj (T₁.obj₁ ⊞ T₂.obj₁)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biprod.total,
      CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, z₁.eq_of_tgt ((homologyFunctor C 1).map biprod.fst) 0,
      z₂.eq_of_tgt ((homologyFunctor C 1).map biprod.snd) 0, zero_comp, zero_comp, add_zero]
  exact bigJFixed_sum_third h₁ h₂ hu x y z w hx hy low.1 low'.1 low'.2 za
    (isZero_of_isLE _ 0 1 (by decide))

end HodgeAtoms
