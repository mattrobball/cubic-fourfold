module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
import Mathlib.Tactic

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}

/-- The degreewise limit submodule of a completion is preserved by a completion map that has a
canonical-map formula, uniform truncation control, and preserves the corresponding raw submodule
and grading. -/
theorem degreewiseLimitIn_map_completion
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (L : degreewiseBulkCoordinateCompletion data.quotData →ₐ[R]
      degreewiseBulkCoordinateCompletion data.quotData)
    (Pmap : ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d) →ₐ[R]
      ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d))
    (hcanon : ∀ p, L (degreewiseCompletionCanonicalMap data.quotData p) =
      degreewiseCompletionCanonicalMap data.quotData (Pmap p))
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x,
      (∀ w : ℤ, (data.quotData.quotientTower w).limπ m
        (degreewiseCompletionComponent data.quotData x w) = 0) →
      ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData (L x) w) = 0)
    (hgraded : ∀ (w : ℤ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      NatBulkSuperPolynomialAlgebra R d),
      x ∈ data.grading w → Pmap x ∈ data.grading w)
    (T : Submodule R ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      NatBulkSuperPolynomialAlgebra R d))
    (hT : ∀ x ∈ T, Pmap x ∈ T)
    (y : degreewiseBulkCoordinateCompletion data.quotData)
    (hlim : degreewiseLimitIn data.quotData T y) :
    degreewiseLimitIn data.quotData T (L y) := by
  classical
  intro w n
  let q := data.quotData
  obtain ⟨m, hm⟩ := hcontrol n
  let yDS : (⨁ u : ℤ, ↥((q.quotientTower u).lim)) := y
  let supp : Finset ℤ := DFinsupp.support yDS
  let g : (u : ℤ) → data.grading u := fun u =>
    if hu : u ∈ supp then Classical.choose (hlim u m) else 0
  have hg_mem : ∀ u : ℤ, (g u : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      NatBulkSuperPolynomialAlgebra R d) ∈ T := by
    intro u
    by_cases hu : u ∈ supp
    · simp only [g, dif_pos hu]
      exact (Classical.choose_spec (hlim u m)).1
    · simp only [g, dif_neg hu]
      exact T.zero_mem
  let p0 : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d :=
    ∑ u ∈ supp, (g u : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d)
  have hp0_mem : p0 ∈ T := by
    refine T.sum_mem fun u _ => ?_
    exact hg_mem u
  have hdiff_lim : ∀ u : ℤ,
      (q.quotientTower u).limπ m
        (degreewiseCompletionComponent q (y - degreewiseCompletionCanonicalMap q p0) u) = 0 := by
    intro u
    rw [degreewiseCompletionComponent_sub, map_sub]
    rw [component_canonicalMap_finset_sum q supp g u]
    by_cases hu : u ∈ supp
    · rw [if_pos hu]
      have hgu : g u = Classical.choose (hlim u m) := by simp [g, hu]
      rw [hgu, ← (Classical.choose_spec (hlim u m)).2, sub_self]
    · rw [if_neg hu]
      have hyu : degreewiseCompletionComponent q y u = 0 := by
        have hnot : yDS u = 0 := DFinsupp.notMem_support_iff.mp hu
        exact hnot
      rw [hyu]
      exact sub_self ((q.quotientTower u).limπ m 0)
  have hLdiff : ∀ u : ℤ,
      (q.quotientTower u).limπ n
        (degreewiseCompletionComponent q (L y) u) =
      (q.quotientTower u).limπ n
        (degreewiseCompletionComponent q (L (degreewiseCompletionCanonicalMap q p0)) u) := by
    intro u
    have hz := hm (y - degreewiseCompletionCanonicalMap q p0) hdiff_lim u
    have hsub : L (y - degreewiseCompletionCanonicalMap q p0) =
        L y - L (degreewiseCompletionCanonicalMap q p0) := map_sub L _ _
    rw [hsub, degreewiseCompletionComponent_sub, map_sub, sub_eq_zero] at hz
    exact hz
  let g' : data.grading w :=
    ⟨Pmap (g w : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d),
      hgraded w (g w) (g w).2⟩
  refine ⟨g', hT (g w) (hg_mem w), ?_⟩
  rw [hLdiff w]
  have hLcanon : L (degreewiseCompletionCanonicalMap q p0) =
      degreewiseCompletionCanonicalMap q (Pmap p0) := hcanon p0
  rw [hLcanon]
  have hp0_sum : Pmap p0 = ∑ u ∈ supp,
      ((⟨Pmap (g u : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
          NatBulkSuperPolynomialAlgebra R d),
        hgraded u (g u) (g u).2⟩ : data.grading u) :
          (S ⊗[R] AddMonoidAlgebra R M) ⊗[R] NatBulkSuperPolynomialAlgebra R d) := by
    change Pmap (∑ u ∈ supp, (g u : _)) = _
    rw [map_sum]
  rw [hp0_sum]
  have hcomp_canon := component_canonicalMap_finset_sum q supp
    (fun u => (⟨Pmap (g u : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        NatBulkSuperPolynomialAlgebra R d),
      hgraded u (g u) (g u).2⟩ : data.grading u)) w
  rw [hcomp_canon]
  by_cases hw : w ∈ supp
  · rw [if_pos hw]
  · rw [if_neg hw]
    have hgw : g w = 0 := by simp [g, hw]
    have hg'0 : g' = 0 := by
      apply Subtype.ext
      change Pmap (g w : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        NatBulkSuperPolynomialAlgebra R d) = 0
      rw [show (g w : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        NatBulkSuperPolynomialAlgebra R d) = 0 from by
          rw [hgw]; rfl]
      exact map_zero Pmap
    rw [hg'0]
    dsimp only [q]
    simp

end HodgeAtoms
