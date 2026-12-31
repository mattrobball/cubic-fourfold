module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.z_bulk_series_ring

@[expose] public section

namespace HodgeAtoms

/-- Read an admissible monomial coefficient in a specified total degree of the
signed bulk series ring with the even variable z. The bottom index represents z. -/
@[blueprint "z_bulk_series_coefficient"]
noncomputable def zBulkSeriesCoefficient
    {𝕜 R : Type*} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R]
    (pieces : ℤ → Submodule 𝕜 R) [GradedAlgebra pieces]
    {J : Type*} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (hEven : ∀ w : ℤ, Odd w → pieces w = ⊥)
    (hParity : ∀ j, (d j : ZMod 2) = ε j)
    (w : ℤ) (I : WithBot J →₀ ℕ)
    (hI : ∀ j : WithBot J, Option.elim j 0 ε = 1 → I j ≤ 1)
    (x : (zBulkSeriesRing pieces d ε hEven hParity).1.1) : R := by
  let zDegree : WithBot J → ℤ := fun j => Option.elim j 2 d
  let zParity : WithBot J → ZMod 2 := fun j => Option.elim j 0 ε
  have hZParity : ∀ j, (zDegree j : ZMod 2) = zParity j := by
    intro j
    cases j with
    | bot => change ((2 : ℤ) : ZMod 2) = 0; decide
    | coe j => exact hParity j
  let F := signedCoefficientFamily pieces zDegree zParity hEven hZParity
  let family := F.2.2.2.1
  letI : ∀ w : ℤ, AddCommGroup (family w) := by
    intro v
    change AddCommGroup (∀ K : ↥F.2.2.1, ↥(pieces (v - Finsupp.weight zDegree K.1)))
    exact @Pi.addCommGroup _ _ fun _ => Submodule.addCommGroup _
  change (DirectSum ℤ family) at x
  exact (x w ⟨I, hI⟩ : R)

end HodgeAtoms
