module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_extend_controlled_map_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_extend_controlled_map_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))

local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])
/-- Extend a homogeneous algebra map whose coefficients vanish to each finite target
precision on some source filtration level. -/
@[blueprint "cone_laurent_extend_controlled_map"]
theorem coneLaurentExtendControlledMap
    (R : Type) [CommRing R] (P : Type) [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (src : QuotientComponentProductData G K J algG mulG)
    (degZ degA : ℤ) (hdegZ : 0 < degZ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (F : P →ₐ[R] ConePoly[R, S, M_tgt, d])
    (hgraded : ∀ (w : ℤ) (a : G w), F a.1 ∈ tgt.grading w)
    (hcontrol : ∀ (w : ℤ) (N M : ℕ), ∃ K₀ : ℕ,
      ∀ (a : G w), a.1 ∈ J K₀ →
      ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) → k < (M : ℤ) →
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) = 0) :
    ∃ (f : ∀ w : ℤ, (src.quotientTower w).lim →ₗ[R] (tgt.quotData.quotientTower w).lim),
      (∀ c : R, f 0 (src.scalarSequence c) = tgt.quotData.scalarSequence c) ∧
      (∀ (u v : ℤ) (x : (src.quotientTower u).lim) (y : (src.quotientTower v).lim),
        f (u + v) (src.coordinatewiseProduct u v x y) =
          tgt.quotData.coordinatewiseProduct u v (f u x) (f v y)) ∧
      (∀ (w : ℤ) (N j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        quotientTowerCoefficientMatches src tgt.quotData w (f w) N
          (fun a : G w => laur.1.2.2 j k
            (coneTensorCoefficient (S := S) d q mb (F a.1)))
        (fun b : tgt.grading w => laur.1.2.2 j k
          (coneTensorCoefficient (S := S) d q mb b.1))) := by
  obtain ⟨f, hmatch⟩ :=
    coneLaurentExtendControlledMapLinear R P src degZ degA S GS laur d M_tgt
      degTgt wtTgt tgt hfin_tgt F.toLinearMap hgraded hcontrol
  obtain ⟨hscalar, hmul⟩ :=
    coneLaurentExtendControlledMapLaws R P src degZ degA hdegZ hdegA S GS laur d M_tgt
      degTgt wtTgt tgt F hgraded f hmatch
  exact ⟨f, hscalar, hmul, hmatch⟩

end HodgeAtoms.BlowupCoefficientRings
