module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.embedding

public section
namespace HodgeAtoms.FormalRuling
open QRR

/-- The finite word expansion indexed by exponents on the full alphabet.
The ordered products retain their original order under the inclusion. -/
theorem wordEval_bulk_ambient {I S : Type*} [LinearOrder I] [Ring S] [Algebra ℂ S] [Module ℚ S]
    {P : ZMod 2 → AddSubgroup S} (hP : IsSuperParity P) (deg : I → ℕ)
    (C : List (ℕ ×ₗ I) → S)
    (hsym : ∀ l x y r, C (l ++ x :: y :: r) =
      (if Odd (letterDeg deg x) ∧ Odd (letterDeg deg y) then (-1 : ℤ) else 1) •
        C (l ++ y :: x :: r))
    (s : Finset (ℕ ×ₗ I)) (K : ℕ) (t : ℕ ×ₗ I → S) (ht : ∀ j, t j ∈ P (letterDeg deg j))
    (u : List (ℕ ×ₗ I)) :
    wordEval deg C s K t u =
      ∑ m ∈ Finset.range (K + 1),
        ∑ μ ∈ ((Finset.univ : Finset (Fin m → ↥s)).image
            (fun w => ∑ i : Fin m, Finsupp.single (w i) 1)).image
              (Finsupp.embDomain (Function.Embedding.subtype (· ∈ s))),
          ((μ.support.sort (· ≤ ·)).map fun j => t j ^ μ j).prod *
            descendantBulkCoefficient (fun j => decide (Odd (letterDeg deg j))) μ
              (fun w => C (w ++ u)) := by
  rw [wordEval_bulk hP deg C hsym s K t ht u]
  refine Finset.sum_congr rfl fun m _ => ?_
  let e : ↥s ↪ ℕ ×ₗ I := Function.Embedding.subtype (· ∈ s)
  rw [Finset.sum_image (Finsupp.embDomain_injective e).injOn]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [descendantBulkCoefficient_embDomain e (fun _ _ h => h),
    Finsupp.support_embDomain, ← Finset.map_sort e μ.support (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ => Iff.rfl), List.map_map]
  simp only [Function.comp_def, Finsupp.embDomain_apply_self]
  rfl

end HodgeAtoms.FormalRuling
