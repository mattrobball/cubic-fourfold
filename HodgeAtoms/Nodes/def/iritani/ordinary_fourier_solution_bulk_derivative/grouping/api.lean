module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import all HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping

public section

open scoped Classical

namespace HodgeAtoms

/-- Unfolding equation for `bulkGroupedCoeff`. -/
theorem bulkGroupedCoeff_def {L J I H D : Type*} [AddCommGroup L] [LinearOrder J]
    [LinearOrder I] [Ring H] [Module ℂ H]
    (theta : J → ℤ) (exponent : D → L) (b : Module.Basis I ℂ H)
    (τ : L → (J →₀ ℕ) → H) (v : L → (J →₀ ℕ) → Polynomial H)
    (d : D) (k : ℕ) (t : I) (P : I →₀ ℕ) (l : L) (m : J →₀ ℕ) :
    bulkGroupedCoeff theta exponent b τ v d k t P l m =
      bulkFamilyProdList theta
        ((fun x : L × (J →₀ ℕ) => (b.repr ((v x.1 x.2).coeff k)) t) ::
          ((P.toMultiset.sort (· ≤ ·)).map fun i => (fun x => (b.repr (τ x.1 x.2)) i)))
        (l - exponent d, m) := by
  rfl

/-- Unfolding equation for `bulkRawGroupIndex`. -/
theorem bulkRawGroupIndex_def {D I L J : Type*} [LinearOrder I] [AddCommMonoid L]
    [LinearOrder J]
    (t : D × ℕ × I × (L × (J →₀ ℕ)) × List (I × (L × (J →₀ ℕ)))) :
    bulkRawGroupIndex t =
      (t.1, t.2.1, t.2.2.1, ((t.2.2.2.2.map Prod.fst : List I) : Multiset I).toFinsupp) := by
  rfl

/-- Unfolding equation for `bulkExpandSummand`. -/
theorem bulkExpandSummand_def {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ) (Fs : List ((L × (J →₀ ℕ)) → ℂ)) (s : L × (J →₀ ℕ))
    (blocks : List (L × (J →₀ ℕ))) :
    bulkExpandSummand theta Fs s blocks =
      if blocks.length = Fs.length ∧ blocks.sum = s then
        ((bulkKoszulSign theta ((blocks.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) :
            ℤ) : ℂ) *
          (Fs.zipWith (fun F x => F x) blocks).prod
      else 0 := by
  rfl

end HodgeAtoms
