module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.localized_homogeneous_chow_class.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.additive_lift.api

public noncomputable section

open scoped DirectSum

namespace HodgeAtoms.Stack

/-- If an `L`-submodule of localized equivariant Chow homology contains every localized
homogeneous equivariant Chow class, then it is the whole module. -/
theorem localizedHomogeneousChowClass_span
    {r : ℕ} (X : AffineEquivariantDMStack ℂ r)
    (P : Submodule (Localization (equivariantChowDenominators.{0} r))
      (LocalizedEquivariantChow X))
    (h : ∀ v (x : EquivariantChowGroup X v),
      localizedHomogeneousChowClass X v x ∈ P) : P = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro z
  refine LocalizedEquivariantChow.inductionOn z ?_ ?_
  · intro a x
    refine DirectSum.induction_on x ?_ ?_ ?_
    · have hzero := LocalizedEquivariantChow.tmul_zero X a
      exact hzero.symm ▸ P.zero_mem
    · intro v c
      rw [← DirectSum.lof_eq_of (R := ℚ) (ι := ℤ)
        (M := fun i => EquivariantChowGroup X i) v c]
      have hvc : LocalizedEquivariantChow.tmul X 1
          (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v c) ∈ P := by
        have hcls := localizedHomogeneousChowClass_eq X v c
        rw [← hcls]
        exact h v c
      have hsmul : LocalizedEquivariantChow.tmul X a
          (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v c) =
          a • LocalizedEquivariantChow.tmul X 1
            (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v c) := by
        have hsm := LocalizedEquivariantChow.smul_tmul X a 1
          (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) v c)
        simpa only [mul_one] using hsm.symm
      rw [hsmul]
      exact P.smul_mem a hvc
    · intro x y hx hy
      have hadd := LocalizedEquivariantChow.tmul_add X a x y
      exact hadd.symm ▸ P.add_mem hx hy
  · intro x y hx hy
    exact P.add_mem hx hy

end HodgeAtoms.Stack
