module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Group.Nat.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_lattice_coefficient_rings

public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

/-- Membership in the grading of `R[z]` with `z` of degree two. -/
theorem mem_gradeBy_two_iff (R : Type) [CommRing R] (w : ℤ) (p : Polynomial R) :
    p ∈ AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2) w ↔
      ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w := by
  change (∀ j, j ∈ p.coeff.support → multiplesHom ℤ 2 j = w) ↔ _
  simp only [Finsupp.mem_support_iff, multiplesHom_apply, nsmul_eq_mul]

set_option maxSynthPendingDepth 3 in
set_option cleanup.letToHave false in
/-- The value of the lattice coefficient rings, with the Laurent completion and the two source
completions given as variables. In this form the value is fast to use. -/
theorem blowupLatticeCoefficientRings_val_of_src
    (A : Type) [AddCommGroup A] (R : Type) [CommRing R]
    (QW : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hQW : ∀ q ∈ QW, q.2 2 = 0)
    (hfib : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW)
    (degL : (A × (Fin 3 → ℤ)) →+ ℤ)
    (r : ℕ) (hr : 2 ≤ r) (s : ℕ) (hs : 0 < (s : ℤ)) (degA : ℤ) (hdegA : degA < 0)
    (hcompat : ∀ v : A × (Fin 3 → ℤ),
      degL ((blowupSubstitutionCoordinates A s).1 v) +
        (blowupSubstitutionCoordinates A s).2 v * degA = degL v)
    (hg1 : degL (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1))
    (hg2 : degL (0, ![0, 0, 1]) = 2)
    (eQW : QW →+ ℝ) (hpos : ∀ q : QW, q ≠ 0 → 0 < eQW q) (hnn : ∀ q : QW, 0 ≤ eQW q)
    (hfin : ∀ B : ℝ, ({q : QW | eQW q < B}).Finite)
    (d : {a : ℕ // 0 < a} → ℕ)
    (φX : (A × (Fin 3 → ℤ)) →+ ℝ) (hφX : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])}, x ≠ 0 → 0 < φX x)
    (φXt : (A × (Fin 3 → ℤ)) →+ ℝ) (hφXt : ∀ x ∈ QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])}, x ≠ 0 → 0 < φXt x)
    (CX : AddSubmonoid (A × (Fin 3 → ℤ))) (hCX : CX = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔ AddSubmonoid.closure {(0, ![0, -1, 1])})
    (CXt : AddSubmonoid (A × (Fin 3 → ℤ))) (hCXt : CXt = QW ⊔ AddSubmonoid.closure {(0, ![0, 1, -1])} ⊔ AddSubmonoid.closure {(0, ![0, 0, 1])})
    (hG : ∀ (w : ℤ) (p : Polynomial R), p ∈ AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2) w ↔
      ∀ j, p.coeff j ≠ 0 → (j : ℤ) * 2 = w)
    (hwX : ∀ c : CX, 0 ≤ (φX.comp CX.subtype) c) (hwXt : ∀ c : CXt, 0 ≤ (φXt.comp CXt.subtype) c)
    (laur : LaurentGradedCompletionData R 2 degA)
    (hlaur : laur = laurentGradedCompletion R 2 (by omega) degA hdegA)
    (srcX : ConeBulkCompletionData R (Polynomial R) (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      CX (degL.comp CX.subtype) (φX.comp CX.subtype) d)
    (hsrcX : srcX = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      CX (degL.comp CX.subtype) (φX.comp CX.subtype) hwX d)
    (srcXt : ConeBulkCompletionData R (Polynomial R) (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      CXt (degL.comp CXt.subtype) (φXt.comp CXt.subtype) d)
    (hsrcXt : srcXt = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
      CXt (degL.comp CXt.subtype) (φXt.comp CXt.subtype) hwXt d) :
    (blowupLatticeCoefficientRings A R QW hQW hfib degL r hr s hs degA hdegA hcompat hg1 hg2
      eQW hpos hnn hfin d φX hφX φXt hφXt).1 =
      ⟨@AlgCat.of R _ laur.1 laur.2.1.toRing laur.2.2.1, srcX.algebra, srcXt.algebra,
        (@coneBulkGradedCompletion R inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
          laur.2.2.2.2.2.1 laur.2.2.2.2.2.2.1 laur.2.2.2.2.2.2.2.2.1
          QW inferInstance (degL.comp QW.subtype) eQW hnn d).algebra,
        (blowupLatticeEmbeds R QW hQW hfib degL r hr s hs degA hdegA hcompat hg1 hg2
        eQW hpos hnn hfin d CX hCX CXt hCXt φX φXt laur
        (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) hG srcX srcXt).1, (blowupLatticeEmbeds R QW hQW hfib degL r hr s hs degA hdegA hcompat hg1 hg2
        eQW hpos hnn hfin d CX hCX CXt hCXt φX φXt laur
        (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) hG srcX srcXt).2⟩ := by
  subst hCX hCXt hlaur
  have h4 := congrArg (fun F => (F φX hφX φXt hφXt).1)
    (blowupLatticeCoefficientRings.eq_def A R QW hQW hfib degL r hr s hs degA hdegA hcompat hg1 hg2
      eQW hpos hnn hfin d)
  beta_reduce at h4
  refine h4.trans ?_
  clear h4
  extract_lets a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  beta_reduce
  extract_lets (onlyGivenNames := true) nX nXt sX sXt
  refine (?_ : Sigma.mk _ _ = _)
  have e4 : sX = srcX := hsrcX.symm
  have e5 : sXt = srcXt := hsrcXt.symm
  clear_value sX sXt
  subst e4 e5
  subst a10 a5 a4 a3 a2 a1
  obtain rfl : hG = a6 := Subsingleton.elim _ _
  generalize_proofs
  with_reducible rfl

end HodgeAtoms
