module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration_public.bulkCoordinateIdealFiltration_descending

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

universe u v



@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration"]
def bulkCoordinateIdealFiltration
    {R : Type*} [CommRing R]
    {P : Type*} [Ring P] [Algebra R P]
    (grading : ℤ × ZMod 2 → Submodule R P) [GradedRing grading]
    [SupercommutativeAlgebra P grading]
    (b : ℕ+ → P)
    (hb : ∀ a, SetLike.IsHomogeneousElem grading (b a)) :
    {J : ℕ+ → {I : Ideal P // Ideal.IsHomogeneous grading I ∧ I.IsTwoSided} //
      ∀ n : ℕ+, (J (n + 1)).1 ≤ (J n).1} := by
  let J : ℕ+ → {I : Ideal P // Ideal.IsHomogeneous grading I ∧ I.IsTwoSided} :=
    fun n => by
      let generators : Set P :=
        {x | (∃ i : {a : ℕ+ // a ≤ n}, b i.1 ^ (n : ℕ) = x) ∨
          ∃ a : {a : ℕ+ // n < a}, b a.1 = x}
      have hGenerators : ∀ x ∈ generators, SetLike.IsHomogeneousElem grading x := by
        intro x hx
        change (∃ i : {a : ℕ+ // a ≤ n}, b i.1 ^ (n : ℕ) = x) ∨
          ∃ a : {a : ℕ+ // n < a}, b a.1 = x at hx
        rcases hx with hpow | htail
        · rcases hpow with ⟨i, rfl⟩
          have pow_homogeneous : ∀ k : ℕ,
              SetLike.IsHomogeneousElem grading (b i.1 ^ k) := by
            intro k
            induction k with
            | zero =>
                simpa using SetLike.isHomogeneousElem_one grading
            | succ k ih =>
                simpa [pow_succ] using SetLike.IsHomogeneousElem.mul ih (hb i.1)
          exact pow_homogeneous n
        · rcases htail with ⟨a, rfl⟩
          exact hb a.1
      let I : Ideal P := Ideal.span generators
      have hIhom : Ideal.IsHomogeneous grading I :=
        Ideal.homogeneous_span grading generators hGenerators
      refine ⟨I, ?_⟩
      constructor
      · exact hIhom
      · apply Ideal.IsTwoSided.mk
        intro x r hx
        classical
        have hxComponents : ∀ i,
            (DirectSum.decompose grading x i : P) ∈ I :=
          (Ideal.IsHomogeneous.mem_iff grading hIhom).mp hx
        have hprod (i j : ℤ × ZMod 2) :
            (DirectSum.decompose grading x i : P) *
              (DirectSum.decompose grading r j : P) ∈ I := by
          have hiHom : (DirectSum.decompose grading x i : P) ∈ grading i :=
            (DirectSum.decompose grading x i).property
          have hjHom : (DirectSum.decompose grading r j : P) ∈ grading j :=
            (DirectSum.decompose grading r j).property
          have hleft := Ideal.mul_mem_left I
            (DirectSum.decompose grading r j : P) (hxComponents i)
          have hiHom' : (DirectSum.decompose grading x i : P) ∈
              HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.SupercommutativeRing.grading i := by
            rw [← SupercommutativeAlgebra.grading_eq_ringGrading (moduleGrading := grading) i]
            exact hiHom
          have hjHom' : (DirectSum.decompose grading r j : P) ∈
              HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.SupercommutativeRing.grading j := by
            rw [← SupercommutativeAlgebra.grading_eq_ringGrading (moduleGrading := grading) j]
            exact hjHom
          have hswap := HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse.SupercommutativeRing.supercomm hiHom' hjHom'
          by_cases hij : i.2 = 1 ∧ j.2 = 1
          · simpa [hswap, hij] using I.neg_mem hleft
          · simpa [hswap, hij] using hleft
        rw [← DirectSum.sum_support_decompose grading x,
          ← DirectSum.sum_support_decompose grading r]
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine sum_mem ?_
        intro i hi
        refine sum_mem ?_
        intro j hj
        exact hprod j i
  refine ⟨J, ?_⟩
  intro n
  change
    Ideal.span
        {x | (∃ i : {a : ℕ+ // a ≤ n + 1},
                b i.1 ^ ((n + 1 : ℕ+) : ℕ) = x) ∨
          ∃ a : {a : ℕ+ // n + 1 < a}, b a.1 = x} ≤
      Ideal.span
        {x | (∃ i : {a : ℕ+ // a ≤ n}, b i.1 ^ (n : ℕ) = x) ∨
          ∃ a : {a : ℕ+ // n < a}, b a.1 = x}
  exact bulkCoordinateIdealFiltration_descending b n

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
