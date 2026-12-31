module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

/-- Precomposition against all objects in degrees at least n tests surjectivity
on degree n after a right t-exact functor, if the source lies in degrees at most n. -/
theorem epiHomology_of_precomp_injective
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
    (n : ℤ) (hF : ∀ K : DerivedCategory C, K.IsLE (n-1) → (F.obj K).IsLE (n-1))
    {X Y : DerivedCategory C} (f : X ⟶ Y) (hX : X.IsLE n)
    (hf : ∀ N : DerivedCategory C, N.IsGE n → Function.Injective (fun g : Y ⟶ N => f ≫ g)) :
    Epi ((DerivedCategory.homologyFunctor D n).map (F.map f)) := by
  obtain ⟨Z,g,h,hT⟩ := distinguished_cocone_triangle f
  let t := DerivedCategory.TStructure.t (C := C)
  have hZ : Z.IsLE (n-1) := by
    refine (t.isLE_iff_orthogonal (n-1) n (by omega) Z).mpr ?_
    intro N k hN
    have hg : g ≫ k = 0 := by
      apply hf N hN
      have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      simp only [← Category.assoc, hfg, zero_comp, comp_zero]
    obtain ⟨l, rfl⟩ := Triangle.yoneda_exact₃ _ hT k hg
    have : t.IsLE (X⟦(1 : ℤ)⟧) (n-1) := t.isLE_shift X n 1 (n-1) (by omega)
    rw [t.zero_of_isLE_of_isGE l (n-1) n (by omega) this hN, comp_zero]
  have hz := (DerivedCategory.isLE_iff _ (n-1)).mp (hF Z hZ) n (by omega)
  exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _
    (F.map_distinguished _ hT) n).mpr (hz.eq_of_tgt _ _)

end HodgeAtoms.Stack
