module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Regular.RegularSequence

import StacksFrontier.RingTheory.CohenMacaulay.Equidimensional
import StacksFrontier.RingTheory.CohenMacaulay.MvPolynomial
import StacksFrontier.RingTheory.CohenMacaulay.Witnesses
import StacksFrontier.Topology.Dimension.Equidimensional

public section

namespace HodgeAtoms

/-- At a maximal ideal containing the relations, a finite polynomial presentation of expected
dimension has a regular sequence of localized defining equations.

Proof: Stacks 00R9 (`Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular`)
for the Cohen–Macaulay (Stacks 00ND), equidimensional polynomial ring `K[ι]` of dimension `n + m`. -/
@[blueprint "polynomial_field_presentation_local_regular"]
theorem polynomial_field_presentation_local_regular
    {K B ι : Type*} [Field K] [CommRing B] [Algebra K B] [Finite ι]
    {n m : ℕ} (Q : Algebra.Presentation K B ι (Fin m))
    (hcard : Nat.card ι = n + m) (hdim : ringKrullDim B ≤ n)
    (M : Ideal (MvPolynomial ι K)) [M.IsMaximal]
    (hrel : Ideal.span (Set.range Q.relation) ≤ M) :
    RingTheory.Sequence.IsRegular (Localization.AtPrime M)
      (List.map (algebraMap (MvPolynomial ι K) (Localization.AtPrime M))
        (List.ofFn Q.relation)) := by
  classical
  -- Every local ring of `K[ι]` is Cohen–Macaulay (Stacks 00ND over the field `K`).
  have hCM : ∀ (P : Ideal (MvPolynomial ι K)) [P.IsPrime],
      Stacks.Module.IsMaximalCohenMacaulay (Localization.AtPrime P) (Localization.AtPrime P) := by
    intro P _
    refine Stacks.Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial ?_ P _
    intro p _
    refine Stacks.Module.isMaximalCohenMacaulay_self_of_ringKrullDim_eq_zero ?_
    refine le_antisymm ?_ ringKrullDim_nonneg_of_nontrivial
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans (ringKrullDim_eq_zero_of_field K).le
  have hequi : Stacks.TopologicalSpace.Equidimensional (PrimeSpectrum (MvPolynomial ι K)) :=
    .of_preirreducibleSpace _
  have hdimP : ringKrullDim (MvPolynomial ι K) = ((n + m : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ← hcard]
    simp
  have hofList : Ideal.ofList (List.ofFn Q.relation) = Q.ker := by
    rw [← Q.span_range_relation_eq_ker]
    unfold Ideal.ofList
    congr 1
    ext x
    simp [List.mem_ofFn]
  have hne : Ideal.ofList (List.ofFn Q.relation) ≠ ⊤ := by
    intro htop
    rw [hofList] at htop
    have hle : Ideal.span (Set.range Q.relation) ≤ M := hrel
    rw [Q.span_range_relation_eq_ker, htop] at hle
    exact (inferInstance : M.IsMaximal).ne_top (top_le_iff.mp hle)
  have hdim : ringKrullDim (MvPolynomial ι K ⧸ Ideal.ofList (List.ofFn Q.relation)) +
      (List.ofFn Q.relation).length ≤ ((n + m : ℕ) : WithBot ℕ∞) := by
    have e : (MvPolynomial ι K ⧸ Ideal.ofList (List.ofFn Q.relation)) ≃+* B :=
      (Ideal.quotEquivOfEq hofList).trans Q.quotientEquiv.toRingEquiv
    rw [ringKrullDim_eq_of_ringEquiv e, List.length_ofFn]
    calc ringKrullDim B + (m : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) + (m : WithBot ℕ∞) := by
          gcongr
      _ = ((n + m : ℕ) : WithBot ℕ∞) := by push_cast; rfl
  have h := (Stacks.Module.IsMaximalCohenMacaulay.ringKrullDim_quotient_add_length_eq_and_isRegular
    (k := K) hCM hequi (n + m) hdimP (List.ofFn Q.relation) hne hdim).2 M
      (by rw [hofList, ← Q.span_range_relation_eq_ker]; exact hrel) (Localization.AtPrime M)
  exact h

end HodgeAtoms
