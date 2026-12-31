module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.homologyMap_isIso_of_preservesIsLE

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Let `F` be a triangulated functor between derived categories that sends complexes with
cohomology in degrees at most `m` to such complexes, for every `m`. If `L` and `M` have
cohomology in degrees at most `n` and `q : L ⟶ M` induces an isomorphism on degree-`n`
cohomology, then `F q` induces an isomorphism on degree-`n` cohomology. No hypothesis on
degree `n - 1` is needed: apply the epimorphism version to the `≥ n` truncations, whose
degree-`n - 1` cohomology vanishes, and transport along the truncation projections. -/
@[blueprint "homology_map_iso_of_isLE_of_preserves_isLE"]
theorem homologyMap_isIso_of_isLE_of_preservesIsLE
    {𝒜 ℬ : Type*} [Category 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
    [Category ℬ] [Abelian ℬ] [HasDerivedCategory ℬ]
    (F : DerivedCategory 𝒜 ⥤ DerivedCategory ℬ) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ (m : ℤ) (K : DerivedCategory 𝒜), K.IsLE m → (F.obj K).IsLE m)
    (L M : DerivedCategory 𝒜) (n : ℤ) (hL : L.IsLE n) (hM : M.IsLE n)
    (q : L ⟶ M)
    (hq : IsIso ((DerivedCategory.homologyFunctor 𝒜 n).map q)) :
    IsIso ((DerivedCategory.homologyFunctor ℬ n).map (F.map q)) := by
  haveI := hL
  haveI := hM
  haveI := hq
  -- On degree `n`, the `≥ n` truncation projection from an object in degrees `≤ n`
  -- is an isomorphism: in the truncation triangle, the other terms vanish in degree `n`.
  have hπ : ∀ X : DerivedCategory 𝒜, X.IsLE n →
      IsIso ((DerivedCategory.homologyFunctor 𝒜 n).map
        ((DerivedCategory.TStructure.t.truncGEπ n).app X)) := by
    intro X hX
    haveI := hX
    have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished n X
    haveI hmono : Mono ((DerivedCategory.homologyFunctor 𝒜 n).map
        ((DerivedCategory.TStructure.t.triangleLTGE n).obj X).mor₂) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT n).2
        ((DerivedCategory.isZero_of_isLE
          ((DerivedCategory.TStructure.t.truncLT n).obj X) (n - 1) n (by omega)).eq_of_src _ _)
    haveI hepi : Epi ((DerivedCategory.homologyFunctor 𝒜 n).map
        ((DerivedCategory.TStructure.t.triangleLTGE n).obj X).mor₂) :=
      (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT n (n + 1) (by omega)).2
        ((DerivedCategory.isZero_of_isLE
          ((DerivedCategory.TStructure.t.truncLT n).obj X) (n - 1) (n + 1)
          (by omega)).eq_of_tgt _ _)
    show IsIso ((DerivedCategory.homologyFunctor 𝒜 n).map
      ((DerivedCategory.TStructure.t.triangleLTGE n).obj X).mor₂)
    exact isIso_of_mono_of_epi _
  haveI hπL := hπ L hL
  haveI hπM := hπ M hM
  -- Hence the truncation of `q` is an isomorphism on degree-`n` cohomology.
  have htrunc : IsIso ((DerivedCategory.homologyFunctor 𝒜 n).map
      ((DerivedCategory.TStructure.t.truncGE n).map q)) := by
    have hnat := congrArg (DerivedCategory.homologyFunctor 𝒜 n).map
      ((DerivedCategory.TStructure.t.truncGEπ n).naturality q)
    simp only [Functor.map_comp, Functor.id_map] at hnat
    haveI : IsIso ((DerivedCategory.homologyFunctor 𝒜 n).map
        ((DerivedCategory.TStructure.t.truncGEπ n).app L) ≫
        (DerivedCategory.homologyFunctor 𝒜 n).map
          ((DerivedCategory.TStructure.t.truncGE n).map q)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left
      ((DerivedCategory.homologyFunctor 𝒜 n).map
        ((DerivedCategory.TStructure.t.truncGEπ n).app L))
      ((DerivedCategory.homologyFunctor 𝒜 n).map
        ((DerivedCategory.TStructure.t.truncGE n).map q))
  -- Both truncation projections through `F`: epimorphism in degree `n - 1` onto zero.
  have hFL : IsIso ((DerivedCategory.homologyFunctor ℬ n).map
      (F.map ((DerivedCategory.TStructure.t.truncGEπ n).app L))) :=
    homologyMap_isIso_of_preservesIsLE F hF L
      ((DerivedCategory.TStructure.t.truncGE n).obj L) n hL inferInstance
      ((DerivedCategory.TStructure.t.truncGEπ n).app L)
      (by
        have hz : Limits.IsZero ((DerivedCategory.homologyFunctor 𝒜 (n - 1)).obj
            ((DerivedCategory.TStructure.t.truncGE n).obj L)) :=
          DerivedCategory.isZero_of_isGE _ n (n - 1) (by omega)
        exact ⟨fun {Z} {g h} _ => hz.eq_of_src g h⟩) hπL
  have hFM : IsIso ((DerivedCategory.homologyFunctor ℬ n).map
      (F.map ((DerivedCategory.TStructure.t.truncGEπ n).app M))) :=
    homologyMap_isIso_of_preservesIsLE F hF M
      ((DerivedCategory.TStructure.t.truncGE n).obj M) n hM inferInstance
      ((DerivedCategory.TStructure.t.truncGEπ n).app M)
      (by
        have hz : Limits.IsZero ((DerivedCategory.homologyFunctor 𝒜 (n - 1)).obj
            ((DerivedCategory.TStructure.t.truncGE n).obj M)) :=
          DerivedCategory.isZero_of_isGE _ n (n - 1) (by omega)
        exact ⟨fun {Z} {g h} _ => hz.eq_of_src g h⟩) hπM
  haveI := hFL
  haveI := hFM
  -- The truncation of `q` through `F`.
  have hepiTrunc : Epi ((DerivedCategory.homologyFunctor 𝒜 (n - 1)).map
      ((DerivedCategory.TStructure.t.truncGE n).map q)) :=
    (DerivedCategory.isZero_of_isGE _ n (n - 1) (by omega)).epi _
  haveI hFtrunc : IsIso ((DerivedCategory.homologyFunctor ℬ n).map
      (F.map ((DerivedCategory.TStructure.t.truncGE n).map q))) :=
    homologyMap_isIso_of_preservesIsLE F hF _ _ n inferInstance inferInstance _
      hepiTrunc htrunc
  -- Naturality of the projections through `F`, then cancel the isomorphisms.
  have hnatF := congrArg (DerivedCategory.homologyFunctor ℬ n).map
    (congrArg F.map ((DerivedCategory.TStructure.t.truncGEπ n).naturality q))
  simp only [Functor.map_comp, Functor.id_map] at hnatF
  haveI : IsIso ((DerivedCategory.homologyFunctor ℬ n).map (F.map q) ≫
      (DerivedCategory.homologyFunctor ℬ n).map
        (F.map ((DerivedCategory.TStructure.t.truncGEπ n).app M))) := by
    rw [hnatF]; infer_instance
  exact IsIso.of_isIso_comp_right ((DerivedCategory.homologyFunctor ℬ n).map (F.map q))
    ((DerivedCategory.homologyFunctor ℬ n).map
      (F.map ((DerivedCategory.TStructure.t.truncGEπ n).app M)))

end HodgeAtoms.Stack
