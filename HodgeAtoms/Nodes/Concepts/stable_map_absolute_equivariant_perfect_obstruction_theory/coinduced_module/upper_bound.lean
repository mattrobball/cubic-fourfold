module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Complexes without terms above degree one, and homology in a class of objects
-/

public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- An object property closed under kernels and cokernels contains the homology of complexes with
terms in it. -/
theorem prop_homology_of_prop {A : Type*} [Category* A] [Abelian A] (P : ObjectProperty A)
    [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] (S : ShortComplex A) (h₁ : P S.X₁)
    (h₂ : P S.X₂) (h₃ : P S.X₃) : P S.homology :=
  P.prop_of_isColimit_cokernelCofork S.homologyIsCokernel h₁
    (P.prop_of_isLimit_kernelFork S.cyclesIsKernel h₂ h₃)

/-- A complex with zero terms above degree one is exact above degree zero exactly when its
differential into degree one is an epimorphism. -/
theorem isLE_zero_iff_epi {A : Type*} [Category* A] [Abelian A] (K : CochainComplex A ℤ)
    (hK : ∀ i : ℤ, 1 < i → IsZero (K.X i)) : K.IsLE 0 ↔ Epi (K.d 0 1) := by
  have h₁ : K.ExactAt 1 ↔ Epi (K.d 0 1) := by
    rw [K.exactAt_iff' 0 1 2 (by simp) (by simp)]
    exact ShortComplex.exact_iff_epi _ ((hK 2 (by lia)).eq_of_tgt _ _)
  rw [K.isLE_iff, ← h₁]
  refine ⟨fun h => h 1 (by lia), fun h i hi => ?_⟩
  obtain rfl | hi' := eq_or_ne i 1
  · exact h
  · exact ShortComplex.exact_of_isZero_X₂ _ (hK i (by lia))

end HodgeAtoms
