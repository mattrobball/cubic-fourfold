module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_poly_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_to_laurent_polynomial_control
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_extend_controlled_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

/-- Degreewise continuous extension of the polynomial substitution `coneToLaurentPolyMap`
to compatible quotient sequences over a commutative ring `R`, preserving scalar sequences,
coordinatewise homogeneous products, and surviving target monomial coefficients. -/
@[blueprint "cone_to_laurent_extension"]
theorem coneToLaurentExtension
    (R : Type) [CommRing R]
    (degZ : ℤ) (hdegZ : 0 < degZ)
    (degA : ℤ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔ ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M_src : Type) [AddCommMonoid M_src]
    (degSrc : M_src →+ ℤ) (wtSrc : M_src →+ ℝ)
    (M_tgt : Type) [AddCommMonoid M_tgt]
    (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M_src degSrc wtSrc d)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (π : M_src →+ M_tgt) (ν : M_src →+ ℤ)
    (hdeg : ∀ c : M_src, degTgt (π c) + ν c * degA = degSrc c)
    (hcutoff : ∀ (w : ℤ) (N M : ℕ), ∃ K : ℕ,
      ∀ (j : ℕ) (c : M_src)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
              Finset {a : {n : ℕ // 0 < n} // Odd (d a)}),
        (j : ℤ) * degZ + degSrc c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = w →
        ((∀ a : {a : {n : ℕ // 0 < n} // Even (d a)},
            (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
         (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        wtTgt (π c) < ((N + 1 : ℕ) : ℝ) →
        ν c < (M : ℤ) →
        wtSrc c < ((K + 1 : ℕ) : ℝ)) :
    ∃ (f : ∀ w : ℤ, (src.quotData.quotientTower w).lim →ₗ[R]
        (tgt.quotData.quotientTower w).lim),
      (∀ c : R, f 0 (src.quotData.scalarSequence c) =
        tgt.quotData.scalarSequence c) ∧
      (∀ (u v : ℤ) (x : (src.quotData.quotientTower u).lim)
        (y : (src.quotData.quotientTower v).lim),
        f (u + v) (src.quotData.coordinatewiseProduct u v x y) =
          tgt.quotData.coordinatewiseProduct u v (f u x) (f v y)) ∧
      (∀ (w : ℤ) (N j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) →
        ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
            (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        letI : Ring ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] BulkPoly[R, d]) := inferInstance
        letI : Algebra R ((Polynomial R ⊗[R] AddMonoidAlgebra R M_src) ⊗[R] BulkPoly[R, d]) := inferInstance
        letI : Ring ((S ⊗[R] AddMonoidAlgebra R M_tgt) ⊗[R] BulkPoly[R, d]) := inferInstance
        letI : Algebra R ((S ⊗[R] AddMonoidAlgebra R M_tgt) ⊗[R] BulkPoly[R, d]) := inferInstance
        quotientTowerCoefficientMatches src.quotData tgt.quotData w (f w) N
          (fun a : src.grading w =>
            ((coneTensorCoefficient (S := LaurentPolynomial (Polynomial R)) d q mb
              (coneToLaurentPolyMap R π ν BulkPoly[R, d] a.1)).coeff k).coeff j)
          (fun b : tgt.grading w => laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb b.1))) := by
  obtain ⟨F, hgraded, hcoeff, hcontrol⟩ :=
    coneToLaurentPolynomialControl R degZ hdegZ degA hdegA S GS laur d GPoly hGPoly
      M_src degSrc wtSrc M_tgt degTgt wtTgt src tgt π ν hdeg hcutoff
  obtain ⟨f, hscalar, hmul, hmatch⟩ :=
    coneLaurentExtendControlledMap R _ src.quotData degZ degA hdegZ hdegA
      S GS laur d M_tgt degTgt wtTgt tgt hfin_tgt F hgraded hcontrol
  refine ⟨f, hscalar, hmul, ?_⟩
  intro w N j k q mb hq hb
  have heq := funext (fun a : src.grading w => hcoeff w a j k q mb)
  rw [← heq]
  exact hmatch w N j k q mb hq hb

end HodgeAtoms.BlowupCoefficientRings
