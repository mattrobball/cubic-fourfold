module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Let `F` be a triangulated functor between derived categories of abelian categories that
sends complexes with cohomology in degrees at most `m` to such complexes, for every `m`. If `L`
and `M` have cohomology in degrees at most `n`, and `q : L ⟶ M` induces an epimorphism on
degree-`(n - 1)` cohomology and an isomorphism on degree-`n` cohomology, then `F q` induces an
isomorphism on degree-`n` cohomology. -/
@[blueprint "homology_map_iso_of_preserves_isLE"]
theorem homologyMap_isIso_of_preservesIsLE
    {𝒜 ℬ : Type*} [Category 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
    [Category ℬ] [Abelian ℬ] [HasDerivedCategory ℬ]
    (F : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ (m : ℤ) (K : DerivedCategory 𝒜), K.IsLE m → (F.obj K).IsLE m)
    (L M : DerivedCategory 𝒜) (n : ℤ) (hL : L.IsLE n) (hM : M.IsLE n)
    (q : L ⟶ M)
    (hq' : Epi ((DerivedCategory.homologyFunctor 𝒜 (n - 1)).map q))
    (hq : IsIso ((DerivedCategory.homologyFunctor 𝒜 n).map q)) :
    IsIso ((DerivedCategory.homologyFunctor ℬ n).map (F.map q)) := by
  open DerivedCategory in
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle q
  have hZ : ∀ i : ℤ, n - 2 < i → IsZero ((homologyFunctor 𝒜 i).obj Z) := by
    intro i hi
    rcases (show i = n - 1 ∨ i = n ∨ n + 1 ≤ i by omega) with rfl | rfl | hi'
    · have hE := HomologySequence.exact₃ _ hT (n - 1) n
      refine hE.isZero_X₂ ?_ ?_
      · exact (HomologySequence.epi_homologyMap_mor₁_iff _ hT (n - 1)).1 hq'
      · have : Mono ((homologyFunctor 𝒜 n).map q) := inferInstance
        exact (HomologySequence.mono_homologyMap_mor₁_iff _ hT (n - 1) n).1 this
    · have hE := HomologySequence.exact₃ _ hT i (i + 1)
      refine hE.isZero_X₂ ?_ ?_
      · have : Epi ((homologyFunctor 𝒜 i).map q) := inferInstance
        exact (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).1 this
      · exact (isZero_of_isLE L i (i + 1) (by omega)).eq_of_tgt _ _
    · have hE := HomologySequence.exact₃ _ hT i (i + 1)
      refine hE.isZero_X₂ ?_ ?_
      · exact (isZero_of_isLE M n i (by omega)).eq_of_src _ _
      · exact (isZero_of_isLE L n (i + 1) (by omega)).eq_of_tgt _ _
  have hZle : Z.IsLE (n - 2) := (isLE_iff Z (n - 2)).2 hZ
  have hFZ : (F.obj Z).IsLE (n - 2) := hF _ _ hZle
  have hFT := F.map_distinguished _ hT
  have : Mono ((homologyFunctor ℬ n).map (F.map q)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ hFT (n - 1) n).2
      ((isZero_of_isLE (F.obj Z) (n - 2) (n - 1) (by omega)).eq_of_src _ _)
  have : Epi ((homologyFunctor ℬ n).map (F.map q)) :=
    (HomologySequence.epi_homologyMap_mor₁_iff _ hFT n).2
      ((isZero_of_isLE (F.obj Z) (n - 2) n (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end HodgeAtoms.Stack
