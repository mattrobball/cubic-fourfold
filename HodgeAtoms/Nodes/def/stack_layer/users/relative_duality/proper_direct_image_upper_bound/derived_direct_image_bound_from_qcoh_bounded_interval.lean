module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.CategoryTheory.Triangulated.Functor
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v

/-- Bounded-interval step: a triangulated functor commuting with shifts that sends
every `P`-module placed in degree zero to cohomology bounded above by `d` sends every
object with cohomology in a bounded interval `[m, n]` and `P` cohomology in every
degree to cohomology bounded above by `n + d`. -/
@[blueprint "stack_etale_derived_direct_image_bound_from_qcoh_bounded_interval"]
theorem derivedDirectImageBoundBoundedInterval_of_singleBound
    {A B : Type w} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : DerivedCategory A ⥤ DerivedCategory B} [F.CommShift ℤ] [F.IsTriangulated]
    {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    (d : ℤ)
    (hcd : ∀ (M : A), P M → ∀ i : ℤ, d < i → Limits.IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := B) (c := ComplexShape.up ℤ) i).obj
        (F.obj ((DerivedCategory.singleFunctor A 0).obj M)))) :
    ∀ (m n : ℤ) (E : DerivedCategory A), E.IsGE m → E.IsLE n →
      (∀ j : ℤ, P
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := A) (c := ComplexShape.up ℤ) j).obj E)) →
      ∀ i : ℤ, n + d < i → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := B) (c := ComplexShape.up ℤ) i).obj (F.obj E)) := by
  -- The hypothesis on degree-zero singles, restated with the derived homology functor.
  have hcd' : ∀ (M : A), P M →
      (F.obj ((DerivedCategory.singleFunctor A 0).obj M)).IsLE d := by
    intro M hM
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact hcd M hM i hi
  -- Concentrated case: an object in a single degree `m` is its cohomology placed
  -- in degree `m`, which is the degree-zero single shifted by `-m`.
  have hOne : ∀ (m : ℤ) (E : DerivedCategory A), E.IsGE m → E.IsLE m →
      (∀ j : ℤ, P ((DerivedCategory.homologyFunctor A j).obj E)) →
      (F.obj E).IsLE (m + d) := by
    intro m E hGE hLE hP
    haveI : E.IsGE m := hGE
    haveI : E.IsLE m := hLE
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E m
    have hPY : P Y := by
      have eYY : (DerivedCategory.homologyFunctor A m).obj E ≅ Y :=
        ((DerivedCategory.homologyFunctor A m).mapIso e).trans
          ((DerivedCategory.singleFunctorCompHomologyFunctorIso A m).app Y)
      exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso eYY (hP m)
    haveI hsing : (F.obj ((DerivedCategory.singleFunctor A 0).obj Y)).IsLE d := hcd' Y hPY
    have eSingle : ((DerivedCategory.singleFunctor A 0).obj Y)⟦(-m : ℤ)⟧ ≅
        (DerivedCategory.singleFunctor A m).obj Y :=
      ((DerivedCategory.singleFunctors A).shiftIso (-m) m 0 (by ring)).app Y
    have eF : F.obj ((DerivedCategory.singleFunctor A m).obj Y) ≅
        (F.obj ((DerivedCategory.singleFunctor A 0).obj Y))⟦(-m : ℤ)⟧ :=
      (F.mapIso eSingle.symm).trans ((F.commShiftIso (-m)).app _)
    haveI hshift : ((F.obj ((DerivedCategory.singleFunctor A 0).obj Y))⟦(-m : ℤ)⟧).IsLE
        (d + m) :=
      DerivedCategory.TStructure.t.isLE_shift _ d (-m) (d + m) (by ring)
    haveI hsingle_m : (F.obj ((DerivedCategory.singleFunctor A m).obj Y)).IsLE (d + m) :=
      DerivedCategory.TStructure.t.isLE_of_iso eF.symm (d + m)
    have hFE : (F.obj E).IsLE (d + m) :=
      DerivedCategory.TStructure.t.isLE_of_iso (F.mapIso e).symm (d + m)
    rwa [add_comm d m] at hFE
  -- Induction on the interval length.
  have key : ∀ (k : ℕ) (m : ℤ) (E : DerivedCategory A), E.IsGE m →
      E.IsLE (m + (k : ℤ)) →
      (∀ j : ℤ, P ((DerivedCategory.homologyFunctor A j).obj E)) →
      (F.obj E).IsLE (m + (k : ℤ) + d) := by
    intro k
    induction k with
    | zero =>
      intro m E hGE hLE hP
      have hLEm : E.IsLE m := by simpa using hLE
      simpa using hOne m E hGE hLEm hP
    | succ k ih =>
      intro m E hGE hLE hP
      have hcast : m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 := by push_cast; ring
      rw [hcast] at hLE ⊢
      haveI : E.IsGE m := hGE
      haveI : E.IsLE (m + (k : ℤ) + 1) := hLE
      -- `P` holds for every zero object, since it holds for the zero cohomology
      -- object of `E` in degree `m - 1`.
      have hPzero : ∀ X : A, Limits.IsZero X → P X := by
        intro X hX
        have hz : Limits.IsZero ((DerivedCategory.homologyFunctor A (m - 1)).obj E) :=
          DerivedCategory.isZero_of_isGE E m (m - 1) (by omega)
        have e0 : X ≅ (DerivedCategory.homologyFunctor A (m - 1)).obj E :=
          hX.isoZero.trans hz.isoZero.symm
        exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso e0.symm (hP (m - 1))
      have hPL : ∀ j : ℤ, P ((DerivedCategory.homologyFunctor A j).obj
          ((DerivedCategory.TStructure.t.truncLT (m + (k : ℤ) + 1)).obj E)) := by
        intro j
        by_cases hj : j < m + (k : ℤ) + 1
        · haveI : IsIso ((DerivedCategory.homologyFunctor A j).map
              ((DerivedCategory.TStructure.t.truncLTι (m + (k : ℤ) + 1)).app E)) :=
            DerivedCategory.isIso_homologyFunctor_map_truncLTι_app E hj
          exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
            (asIso ((DerivedCategory.homologyFunctor A j).map
              ((DerivedCategory.TStructure.t.truncLTι (m + (k : ℤ) + 1)).app E))).symm
            (hP j)
        · apply hPzero
          exact DerivedCategory.isZero_of_isLE _ (m + (k : ℤ) + 1 - 1) j (by omega)
      have hPR : ∀ j : ℤ, P ((DerivedCategory.homologyFunctor A j).obj
          ((DerivedCategory.TStructure.t.truncGE (m + (k : ℤ) + 1)).obj E)) := by
        intro j
        by_cases hj : m + (k : ℤ) + 1 ≤ j
        · haveI : IsIso ((DerivedCategory.homologyFunctor A j).map
              ((DerivedCategory.TStructure.t.truncGEπ (m + (k : ℤ) + 1)).app E)) :=
            DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app E hj
          exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso
            (asIso ((DerivedCategory.homologyFunctor A j).map
              ((DerivedCategory.TStructure.t.truncGEπ (m + (k : ℤ) + 1)).app E)))
            (hP j)
        · apply hPzero
          exact DerivedCategory.isZero_of_isGE _ (m + (k : ℤ) + 1) j (by omega)
      have hLGE : ((DerivedCategory.TStructure.t.truncLT (m + (k : ℤ) + 1)).obj E).IsGE m :=
        inferInstance
      have hLLE : ((DerivedCategory.TStructure.t.truncLT (m + (k : ℤ) + 1)).obj E).IsLE
          (m + (k : ℤ)) := inferInstance
      have hRGE : ((DerivedCategory.TStructure.t.truncGE (m + (k : ℤ) + 1)).obj E).IsGE
          (m + (k : ℤ) + 1) := inferInstance
      have hRLE : ((DerivedCategory.TStructure.t.truncGE (m + (k : ℤ) + 1)).obj E).IsLE
          (m + (k : ℤ) + 1) := inferInstance
      haveI hL := ih m _ hLGE hLLE hPL
      haveI hL' : (F.obj ((DerivedCategory.TStructure.t.truncLT (m + (k : ℤ) + 1)).obj E)).IsLE
          (m + (k : ℤ) + 1 + d) :=
        DerivedCategory.TStructure.t.isLE_of_le _ (m + (k : ℤ) + d)
          (m + (k : ℤ) + 1 + d) (by omega)
      have hR := hOne (m + (k : ℤ) + 1) _ hRGE hRLE hPR
      have hT := DerivedCategory.TStructure.t.triangleLTGE_distinguished
        (m + (k : ℤ) + 1) E
      have hTF := F.map_distinguished _ hT
      refine DerivedCategory.TStructure.t.isLE₂ (F.mapTriangle.obj
        ((DerivedCategory.TStructure.t.triangleLTGE (m + (k : ℤ) + 1)).obj E)) hTF
        (m + (k : ℤ) + 1 + d) ?_ ?_
      · change (F.obj ((DerivedCategory.TStructure.t.truncLT (m + (k : ℤ) + 1)).obj E)).IsLE _
        exact hL'
      · change (F.obj ((DerivedCategory.TStructure.t.truncGE (m + (k : ℤ) + 1)).obj E)).IsLE _
        exact hR
  intro m n E hGE hLE hP
  by_cases hnm : n < m
  · haveI : E.IsGE m := hGE
    haveI : E.IsLE n := hLE
    have hzE : Limits.IsZero E := DerivedCategory.TStructure.t.isZero E n m hnm
    have hzF : Limits.IsZero (F.obj E) := F.map_isZero hzE
    haveI hle : (F.obj E).IsLE (n + d) :=
      DerivedCategory.TStructure.t.isLE_of_isZero hzF _
    intro i hi
    exact DerivedCategory.isZero_of_isLE (F.obj E) (n + d) i hi
  · push Not at hnm
    have hk : m + ((n - m).toNat : ℤ) = n := by omega
    have hle : (F.obj E).IsLE (n + d) := by
      have h := key (n - m).toNat m E hGE (by rwa [hk]) (fun j => hP j)
      rwa [hk] at h
    intro i hi
    haveI := hle
    exact DerivedCategory.isZero_of_isLE (F.obj E) (n + d) i hi

end HodgeAtoms.Stack
