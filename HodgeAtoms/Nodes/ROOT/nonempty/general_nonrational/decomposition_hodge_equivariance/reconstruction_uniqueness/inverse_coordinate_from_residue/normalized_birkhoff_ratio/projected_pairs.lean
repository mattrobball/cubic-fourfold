module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Real.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
import Mathlib.Data.Int.Interval

public section
namespace HodgeAtoms

/-- At fixed total curve class, bulk monomial and Laurent exponent, separate
lower bounds for the two Laurent families suffice to give finite support. -/
theorem laurent_projected_pairs_finite {L J : Type} [AddCommGroup L] [LinearOrder J]
    (D : AddSubmonoid L) (e : D →+ ℝ)
    (he : ∀ d : D, d ≠ 0 → 0 < e d) (hf : ∀ C, {d : D | e d < C}.Finite)
    (l : L × ℤ) (m : J →₀ ℕ)
    (a b : L → (J →₀ ℕ) → ℤ)
    (S : Set ((L × ℤ) × (J →₀ ℕ)))
    (hS : ∀ s ∈ S, s.1.1 ∈ D ∧ l.1 - s.1.1 ∈ D ∧ s.2 ≤ m ∧
      a s.1.1 s.2 ≤ s.1.2 ∧ b (l.1 - s.1.1) (m - s.2) ≤ l.2 - s.1.2) :
    S.Finite := by
  have hpair := bulkPairFinite (D.prod (⊤ : AddSubmonoid (J →₀ ℕ)))
    (finite_decompositions_prod D _ (finite_decompositions_of_energy D e he hf)
      (fun n _ => finite_decompositions_finsupp n)) (l.1,m)
  refine (hpair.biUnion fun p _ =>
    (Set.finite_Icc (a p.1.1 p.1.2) (l.2 - b p.2.1 p.2.2)).image
      (fun k => ((p.1.1,k),p.1.2))).subset ?_
  rintro ⟨⟨d,k⟩,u⟩ hs
  obtain ⟨hd,hd',hu,hk,hk'⟩ := hS _ hs
  exact Set.mem_iUnion₂.mpr ⟨((d,u),(l.1 - d,m - u)),
    ⟨Prod.ext (add_sub_cancel _ _) (add_tsub_cancel_of_le hu), ⟨hd,trivial⟩, ⟨hd',trivial⟩⟩,
    k, ⟨hk, le_sub_comm.mpr hk'⟩, rfl⟩
end HodgeAtoms
