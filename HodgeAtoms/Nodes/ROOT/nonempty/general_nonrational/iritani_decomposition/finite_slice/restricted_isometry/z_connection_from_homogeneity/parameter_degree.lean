module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_homogeneous
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_degrees_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open scoped BigOperators Classical
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
/-- A homogeneous mirror series on the finite slice keeps its weight after scaling the
Laurent exponent by the stride. Its realization has no positive powers of z. -/
theorem finiteSlice_parameter_degree
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {D : Type} [AddCommMonoid D] {degD : D →+ ℤ} {wt : D →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wt d)
    {K : Type} [Fintype K] {q : K → ℕ} {e : K ↪ Pos} (hd : ∀ j, d (e j) = q j)
    {stride : ℤ} (hs : du * stride = -2) (W : ℤ)
    (u : D → (K →₀ ℕ) → ℤ → ℂ)
    (hw : ∀ β (n : K →₀ ℕ) k, degD β - 2 * k + n.sum (fun j m => (m : ℤ) * (2 - (q j : ℤ))) ≠ W →
      u β n k = 0) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ t : coneBulkCompletedAlgebra data, t ∈ finiteConeBulkCompletion data (Finset.univ.map e) →
      (∀ (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
        (∀ j, Odd (q j) → n j ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient data β
          ((Finsupp.mapDomain e n).subtypeDomain (fun j => Even (d j)),
            (Finsupp.mapDomain e n).support.subtype (fun j => Odd (d j))) t) =
          if z = 0 ∧ stride ∣ k then u β n (k / stride) else 0) →
      ∀ (β : D) (mb : Bulk[d]) (z : ℕ) (k : ℤ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β mb t) ≠ 0 →
        z = 0 ∧ degD β + k * du +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 = W := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  intro t ht hseries β mb z k hn
  have hmem := (mem_finiteConeBulkCompletion data (Finset.univ.map e) t).mp ht β mb
  have hsupport := mt hmem (show coneBulkCoefficient data β mb t ≠ 0 from
    fun h => hn (by rw [h, map_zero]))
  obtain ⟨n, hb, rfl⟩ := bulkIndex_reconstruction hd mb
    ⟨fun i hi => Classical.byContradiction fun h => hsupport (.inl ⟨i, hi, h⟩),
      fun i hi => Classical.byContradiction fun h => hsupport (.inr ⟨i, hi, h⟩)⟩
  rw [hseries β n z k hb] at hn
  split at hn
  · rename_i hk
    refine ⟨hk.1, ?_⟩
    have h := not_not.mp (mt (hw β n (k / stride)) hn)
    have he : k * du = -2 * (k / stride) := by
      rw [← hs, mul_assoc, Int.mul_ediv_cancel' hk.2, mul_comm]
    rw [(mbOf_bidegree hd n hb).1, he]
    omega
  · exact (hn rfl).elim

end HodgeAtoms
