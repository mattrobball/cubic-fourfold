module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Isomorphisms between functors on derived categories, from objects in a single degree

Let `α : F ⟶ G` be a natural transformation between functors on derived categories that respect
cohomological bounds. If `α` is an isomorphism at the objects of a class `P` placed in one degree,
then it is an isomorphism at every complex, bounded or not, with cohomology in `P`.
-/

public section

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

namespace HodgeAtoms

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- For a natural transformation `α` and a map `g` that both functors send to an isomorphism on
cohomology in degree `n`, `α` is an isomorphism on cohomology in degree `n` at the source of `g` if
and only if it is so at the target. -/
private theorem isIso_homology_app_iff {F G : DerivedCategory A ⥤ DerivedCategory B} (α : F ⟶ G)
    {X Y : DerivedCategory A} (g : X ⟶ Y) (n : ℤ)
    (hF : IsIso ((homologyFunctor B n).map (F.map g)))
    (hG : IsIso ((homologyFunctor B n).map (G.map g))) :
    IsIso ((homologyFunctor B n).map (α.app X)) ↔ IsIso ((homologyFunctor B n).map (α.app Y)) := by
  have h : (homologyFunctor B n).map (F.map g) ≫ (homologyFunctor B n).map (α.app Y) =
      (homologyFunctor B n).map (α.app X) ≫ (homologyFunctor B n).map (G.map g) := by
    rw [← Functor.map_comp, ← Functor.map_comp, α.naturality]
  constructor
  · intro hX
    have h1 : IsIso ((homologyFunctor B n).map (F.map g) ≫
        (homologyFunctor B n).map (α.app Y)) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_left ((homologyFunctor B n).map (F.map g)) _
  · intro hY
    have h1 : IsIso ((homologyFunctor B n).map (α.app X) ≫
        (homologyFunctor B n).map (G.map g)) := h ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ ((homologyFunctor B n).map (G.map g))

/-- The cohomology of `τ^{<n} K` lies in a class `P` with a zero object if that of `K` does. -/
private theorem homology_truncLT_prop (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms]
    [P.ContainsZero] {K : DerivedCategory A} (hK : ∀ j : ℤ, P ((homologyFunctor A j).obj K))
    (n j : ℤ) : P ((homologyFunctor A j).obj ((TStructure.t.truncLT n).obj K)) := by
  rcases lt_or_ge j n with hj | hj
  · have := Stacks.DerivedCategory.isIso_homologyMap_truncLTι_app n j hj K
    exact P.prop_of_iso
      (asIso ((homologyFunctor A j).map ((TStructure.t.truncLTι n).app K))).symm (hK j)
  · exact P.prop_of_isZero (isZero_of_isLE _ (n - 1) j (by omega))

/-- Let `α : F ⟶ G` be a natural transformation between functors on derived categories. Suppose `F`
sends maps that are isomorphisms on cohomology in one degree to such maps, and `G` is triangulated
and preserves lower bounds of cohomology, and upper bounds for objects with cohomology in a class
`P`. If `α` is an isomorphism at the objects of `P` placed in any degree, then it is an isomorphism
at every object with cohomology in `P`. -/
@[blueprint "derived_transformation_iso_from_single_degrees"]
theorem isIso_app_of_isIso_app_single (F G : DerivedCategory A ⥤ DerivedCategory B)
    [G.CommShift ℤ] [G.IsTriangulated] (α : F ⟶ G)
    (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (hF : ∀ (X Y : DerivedCategory A) (g : X ⟶ Y) (n : ℤ),
      IsIso ((homologyFunctor A n).map g) → IsIso ((homologyFunctor B n).map (F.map g)))
    (hGG : ∀ (L : DerivedCategory A) (m : ℤ), L.IsGE m → (G.obj L).IsGE m)
    (hGL : ∀ (L : DerivedCategory A) (m : ℤ), (∀ j : ℤ, P ((homologyFunctor A j).obj L)) →
      L.IsLE m → (G.obj L).IsLE m)
    (hα : ∀ M : A, P M → ∀ n : ℤ, IsIso (α.app ((singleFunctor A n).obj M)))
    (K : DerivedCategory A) (hK : ∀ j : ℤ, P ((homologyFunctor A j).obj K)) :
    IsIso (α.app K) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  let L := (TStructure.t.truncLT (n + 1)).obj K
  have hL : ∀ j : ℤ, P ((homologyFunctor A j).obj L) := homology_truncLT_prop P hK (n + 1)
  have hL' : L.IsLE n := inferInstanceAs (TStructure.t.IsLE _ n)
  -- the part of `K` in degrees above `n` does not matter
  have h1 : IsIso ((homologyFunctor B n).map (G.map ((TStructure.t.truncLTι (n + 1)).app K))) :=
    Stacks.DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ _
      (G.map_distinguished _ (TStructure.t.triangleLTGE_distinguished (n + 1) K)) n (n + 1)
      (hGG _ (n + 1) (inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (n + 1)).obj K) _)))
      (by omega)
  have h1' := Stacks.DerivedCategory.isIso_homologyMap_truncLTι_app (n + 1) n (by omega) K
  refine (isIso_homology_app_iff α ((TStructure.t.truncLTι (n + 1)).app K) n
    (hF _ _ _ n h1') h1).mp ?_
  -- the part in degrees below `n` does not matter either
  have h2 : IsIso ((homologyFunctor B n).map (G.map ((TStructure.t.truncGEπ n).app L))) :=
    Stacks.DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ _
      (G.map_distinguished _ (TStructure.t.triangleLTGE_distinguished n L)) n (n - 1)
      (hGL _ (n - 1) (homology_truncLT_prop P hL n)
        (inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT n).obj L) _))) (by omega)
  have h2' := Stacks.Root.DerivedCategory.isIso_homologyMap_truncGEπ_app n n le_rfl L
  refine (isIso_homology_app_iff α ((TStructure.t.truncGEπ n).app L) n (hF _ _ _ n h2') h2).mpr ?_
  -- what is left is concentrated in degree `n`
  have hLE : ((TStructure.t.truncGE n).obj L).IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE n).obj L) n)
  have hGE : ((TStructure.t.truncGE n).obj L).IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE n).obj L) n)
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((TStructure.t.truncGE n).obj L) n
  have hM : P M := by
    have := Stacks.Root.DerivedCategory.isIso_homologyMap_truncGEπ_app n n le_rfl L
    exact P.prop_of_iso (asIso ((homologyFunctor A n).map ((TStructure.t.truncGEπ n).app L)) ≪≫
      (homologyFunctor A n).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso A n).app M) (hL n)
  have h3 : IsIso (α.app ((TStructure.t.truncGE n).obj L)) :=
    (NatTrans.isIso_app_iff_of_iso α e).mpr (hα M hM n)
  infer_instance

/-- Let `α : F ⟶ G` be a natural transformation between triangulated functors on derived
categories which preserve lower bounds of cohomology, and upper bounds for objects with cohomology
in a class `P`. If `α` is an isomorphism at the objects of `P` placed in any degree, then it is an
isomorphism at every object with cohomology in `P`. -/
theorem isIso_app_of_isIso_app_single_of_bounds (F G : DerivedCategory A ⥤ DerivedCategory B)
    [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated] (α : F ⟶ G)
    (P : ObjectProperty A) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (hFG : ∀ (L : DerivedCategory A) (m : ℤ), L.IsGE m → (F.obj L).IsGE m)
    (hFL : ∀ (L : DerivedCategory A) (m : ℤ), (∀ j : ℤ, P ((homologyFunctor A j).obj L)) →
      L.IsLE m → (F.obj L).IsLE m)
    (hGG : ∀ (L : DerivedCategory A) (m : ℤ), L.IsGE m → (G.obj L).IsGE m)
    (hGL : ∀ (L : DerivedCategory A) (m : ℤ), (∀ j : ℤ, P ((homologyFunctor A j).obj L)) →
      L.IsLE m → (G.obj L).IsLE m)
    (hα : ∀ M : A, P M → ∀ n : ℤ, IsIso (α.app ((singleFunctor A n).obj M)))
    (K : DerivedCategory A) (hK : ∀ j : ℤ, P ((homologyFunctor A j).obj K)) :
    IsIso (α.app K) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  let L := (TStructure.t.truncLT (n + 1)).obj K
  have hL : ∀ j : ℤ, P ((homologyFunctor A j).obj L) := homology_truncLT_prop P hK (n + 1)
  have hL' : L.IsLE n := inferInstanceAs (TStructure.t.IsLE _ n)
  have htop (H : DerivedCategory A ⥤ DerivedCategory B) [H.CommShift ℤ] [H.IsTriangulated]
      (hH : ∀ (L : DerivedCategory A) (m : ℤ), L.IsGE m → (H.obj L).IsGE m) :
      IsIso ((homologyFunctor B n).map (H.map ((TStructure.t.truncLTι (n + 1)).app K))) :=
    Stacks.DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ _
      (H.map_distinguished _ (TStructure.t.triangleLTGE_distinguished (n + 1) K)) n (n + 1)
      (hH _ (n + 1) (inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE (n + 1)).obj K) _)))
      (by omega)
  have hbot (H : DerivedCategory A ⥤ DerivedCategory B) [H.CommShift ℤ] [H.IsTriangulated]
      (hH : ∀ (L : DerivedCategory A) (m : ℤ), (∀ j : ℤ, P ((homologyFunctor A j).obj L)) →
        L.IsLE m → (H.obj L).IsLE m) :
      IsIso ((homologyFunctor B n).map (H.map ((TStructure.t.truncGEπ n).app L))) :=
    Stacks.DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ _
      (H.map_distinguished _ (TStructure.t.triangleLTGE_distinguished n L)) n (n - 1)
      (hH _ (n - 1) (homology_truncLT_prop P hL n)
        (inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncLT n).obj L) _))) (by omega)
  refine (isIso_homology_app_iff α ((TStructure.t.truncLTι (n + 1)).app K) n
    (htop F hFG) (htop G hGG)).mp ?_
  refine (isIso_homology_app_iff α ((TStructure.t.truncGEπ n).app L) n
    (hbot F hFL) (hbot G hGL)).mpr ?_
  have hLE : ((TStructure.t.truncGE n).obj L).IsLE n :=
    inferInstanceAs (TStructure.t.IsLE ((TStructure.t.truncGE n).obj L) n)
  have hGE : ((TStructure.t.truncGE n).obj L).IsGE n :=
    inferInstanceAs (TStructure.t.IsGE ((TStructure.t.truncGE n).obj L) n)
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((TStructure.t.truncGE n).obj L) n
  have hM : P M := by
    have := Stacks.Root.DerivedCategory.isIso_homologyMap_truncGEπ_app n n le_rfl L
    exact P.prop_of_iso (asIso ((homologyFunctor A n).map ((TStructure.t.truncGEπ n).app L)) ≪≫
      (homologyFunctor A n).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso A n).app M) (hL n)
  have h3 : IsIso (α.app ((TStructure.t.truncGE n).obj L)) :=
    (NatTrans.isIso_app_iff_of_iso α e).mpr (hα M hM n)
  infer_instance

end HodgeAtoms
