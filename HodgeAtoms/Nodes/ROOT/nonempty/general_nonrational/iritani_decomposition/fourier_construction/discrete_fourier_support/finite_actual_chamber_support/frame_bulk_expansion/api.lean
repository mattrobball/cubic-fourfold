module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_bulk_expansion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_bulk_expansion

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

/-- Every word in the support of the basis-word expansion of a bulk word has
the same length as that bulk word. -/
theorem expandBasisWord_support_length {N : ℕ} {J : Type*} (bc : J → Fin N →₀ Polynomial ℂ)
    {w : List J} {y : List (Fin N)} (hy : y ∈ (expandBasisWord bc w).support) :
    y.length = w.length := by
  classical
  induction w generalizing y with
  | nil =>
      rw [expandBasisWord] at hy
      rw [Finsupp.mem_support_single] at hy
      rw [hy.1]
      rfl
  | cons j w ih =>
      have hmap_cons {i : Fin N} {z : List (Fin N)}
          (h : (Finsupp.mapDomain (List.cons i) (expandBasisWord bc w)) z ≠ 0) :
          ∃ y', z = i :: y' ∧ y' ∈ (expandBasisWord bc w).support := by
        cases z with
        | nil =>
            exfalso
            apply h
            exact Finsupp.mapDomain_of_notMem_range (expandBasisWord bc w) []
              (by rintro ⟨a, ha⟩; cases ha)
        | cons k t =>
            by_cases hik : k = i
            · subst hik
              have hval : (Finsupp.mapDomain (List.cons k) (expandBasisWord bc w)) (k :: t) =
                  (expandBasisWord bc w) t := by
                rw [Finsupp.mapDomain_apply, Finsupp.sum]
                rw [Finset.sum_eq_single t]
                · simp
                · intro a _ hne
                  exact Finsupp.single_eq_of_ne (fun h => hne (List.cons.inj h).2.symm)
                · intro ht
                  rw [Finsupp.notMem_support_iff.mp ht]
                  simp
              refine ⟨t, rfl, Finsupp.mem_support_iff.mpr ?_⟩
              rw [← hval]
              exact h
            · exfalso
              apply h
              exact Finsupp.mapDomain_of_notMem_range (expandBasisWord bc w) (k :: t)
                (by rintro ⟨a, ha⟩; exact hik (List.cons.inj ha).1.symm)
      have hcoeff : ((bc j).sum (fun i c =>
          c • Finsupp.mapDomain (List.cons i) (expandBasisWord bc w))) y ≠ 0 :=
        Finsupp.mem_support_iff.mp (by simpa only [expandBasisWord] using hy)
      rw [Finsupp.sum_apply] at hcoeff
      rw [Finsupp.sum] at hcoeff
      have hex : ∃ i ∈ (bc j).support,
          ((bc j) i • Finsupp.mapDomain (List.cons i) (expandBasisWord bc w)) y ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        apply hcoeff
        exact Finset.sum_eq_zero fun i hi => hnone i hi
      obtain ⟨i, hi, hterm⟩ := hex
      have hmapne : (Finsupp.mapDomain (List.cons i) (expandBasisWord bc w)) y ≠ 0 := by
        intro hzero
        apply hterm
        rw [Finsupp.smul_apply, hzero, smul_zero]
      obtain ⟨z, hyz, hz⟩ := hmap_cons hmapne
      rw [hyz]
      simp only [List.length_cons, ih hz]

end HodgeAtoms
