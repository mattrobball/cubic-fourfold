module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.SubcurveFieldExtension

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
  _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A component of a genus-zero pointed prestable curve with three special points, on which only
one of the markings lies, contains two distinct non-smooth points. -/
theorem exists_two_notMem_smoothLocus_of_specialPointCount_eq_three {K : Type u} [Field K]
    [IsAlgClosed K] {n : ℕ} (C : PointedPrestableFamily (Spec (.of K)) n)
    (hX : Subsingleton (Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1))
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total) (x : Fin n)
    (h3 : specialPointCount C hE.1.genericPoint = 3)
    (hm : ∀ i : Fin n, i ≠ x → ∀ s, C.marking i s ∉ E) :
    ∃ a b : C.total, a ∈ E ∧ b ∈ E ∧ a ≠ b ∧
      a ∉ C.toBase.smoothLocus ∧ b ∉ C.toBase.smoothLocus := by
  have : PrestableFamily C.toBase := C.prestableFamily
  have : IsProper C.toBase := C.prestableFamily.toIsProper
  have : AlgebraicGeometry.IsNoetherian C.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  rw [Stack.specialPointCount_eq_ncard_of_component hX hE] at h3
  obtain ⟨N, hN⟩ : ∃ N : Set C.total, N = {y | y ∈ E ∧ y ∉ C.toBase.smoothLocus} :=
    ⟨_, rfl⟩
  have hnon : N.Nontrivial := by
    rw [← Set.not_subsingleton_iff]
    intro hsub
    have hrange : (Set.range (C.marking x)).Subsingleton := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum K) s t]
    have hsubset : {y : C.total | y ∈ E ∧ (y ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, y ∈ Set.range (C.marking i))} ⊆ N ∪ Set.range (C.marking x) := by
      rintro y ⟨hyE, hy | ⟨i, s, hs⟩⟩
      · left
        rw [hN]
        exact ⟨hyE, hy⟩
      · right
        by_cases hix : i = x
        · subst hix
          exact ⟨s, hs⟩
        · exact absurd (hs ▸ hyE) (hm i hix s)
    have h1 := Set.ncard_le_ncard hsubset (hsub.finite.union hrange.finite)
    have h2 := Set.ncard_union_le N (Set.range (C.marking x))
    have h4 : N.ncard ≤ 1 := (Set.ncard_le_one hsub.finite).mpr fun a ha b hb => hsub ha hb
    have h5 : (Set.range (C.marking x)).ncard ≤ 1 :=
      (Set.ncard_le_one hrange.finite).mpr fun a ha b hb => hrange ha hb
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := hnon
  rw [hN] at ha hb
  exact ⟨a, b, ha.1, hb.1, hab, ha.2, hb.2⟩

end HodgeAtoms
