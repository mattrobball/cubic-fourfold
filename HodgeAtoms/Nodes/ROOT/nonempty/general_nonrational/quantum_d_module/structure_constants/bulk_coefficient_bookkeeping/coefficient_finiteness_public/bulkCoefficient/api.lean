module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile.api

public section

namespace HodgeAtoms

/-- If the evaluations at every tuple of length `∑ j, I j` vanish, the bulk
coefficient at profile `I` vanishes. -/
theorem bulkCoefficient_eq_zero_of_forall {J : Type*} [LinearOrder J] [Fintype J]
    (w : J → ℤ) (a : (m : ℕ) → (Fin m → J) → ℂ)
    (ε : (m : ℕ) → (Fin m → J) → ℤˣ) (I : J → ℕ)
    (h : ∀ ℓ : Fin (∑ j, I j) → J, a (∑ j, I j) ℓ = 0) :
    bulkCoefficient w a ε I = 0 := by
  unfold bulkCoefficient
  apply Finset.sum_eq_zero
  intro ℓ _
  rw [h ℓ]
  simp

/-- At the zero profile, the bulk coefficient is the sign-weighted evaluation at the
unique empty tuple. -/
@[blueprint "bulk_coefficient_zero_profile"]
theorem bulkCoefficient_zero_profile {J : Type*} [LinearOrder J] [Fintype J]
    (w : J → ℤ) (a : (m : ℕ) → (Fin m → J) → ℂ)
    (ε : (m : ℕ) → (Fin m → J) → ℤˣ) (x : Fin 0 → J) :
    bulkCoefficient w a ε 0 =
      ((ε 0 x : ℤ) : ℂ) * (bulkKoszulSign w x : ℂ) * a 0 x := by
  have hx : x = default := Subsingleton.elim x default
  subst hx
  rw [bulkCoefficient.eq_def]
  generalize hm_eq : (∑ j, (0 : J → ℕ) j) = m
  have hm : m = 0 := hm_eq.symm.trans (by simp)
  subst hm
  have hprof : ∀ y : Fin 0 → J, bulkProfile y = 0 :=
    fun y => funext (bulkProfile_empty y)
  simp [hprof]

end HodgeAtoms
