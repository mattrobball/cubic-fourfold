module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Adjoin.Basic
public import HodgeAtoms.Nodes.change.«6e340bac98ba7253a5cf4982».graded_loop_novikov

public noncomputable section

namespace HodgeAtoms

variable (K : Type*) [CommRing K] {M : Type*} [AddCommMonoid M]
  (energy : M →+ ℝ) (degree : M →+ ℤ)


/-- The monomials `q z^k` of `K[z][[M]]`. -/
@[expose] def gradedLoopNovikovMonomial :
    Multiplicative (M × ℕ) →* GradedLoopNovikov K energy degree where
  toFun a := totalDegreeNovikovCompletion.homogeneous energy
    (AddMonoidAlgebra.gradeBy K (multiplesHom ℤ (2 : ℤ))) degree
    (degree a.toAdd.1 + (a.toAdd.2 : ℤ) * 2)
    ⟨TauCeti.NovikovSeries.single a.toAdd.1 (AddMonoidAlgebra.single a.toAdd.2 1), by
      intro q
      by_cases h : q = a.toAdd.1
      · subst h
        rw [TauCeti.NovikovSeries.coeff_single_same, add_sub_cancel_left]
        refine (AddMonoidAlgebra.mem_gradeBy_iff K _ _ _).2 fun k hk => ?_
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hk)]
        simp
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne h]
        exact Submodule.zero_mem _⟩
  map_one' := by
    refine Eq.trans ?_ totalDegreeNovikovCompletion.homogeneous_one
    exact totalDegreeNovikovCompletion.homogeneous_congr (by simp) _ _ rfl
  map_mul' a b := by
    rw [totalDegreeNovikovCompletion.homogeneous_mul]
    refine totalDegreeNovikovCompletion.homogeneous_congr ?_ _ _ ?_
    · simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, map_add, Nat.cast_add]
      ring
    · dsimp only
      rw [TauCeti.NovikovSeries.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul]
      rfl

/-- The `K[z]`-algebra structure of `K[z][[M]]`. -/
@[expose, implicit_reducible] def gradedLoopNovikovAlgebra :
    Algebra (Polynomial K) (GradedLoopNovikov K energy degree) :=
  (Polynomial.aeval (gradedLoopNovikovMonomial K energy degree (.ofAdd (0, 1)))).toAlgebra



end HodgeAtoms
