module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.initial_scalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- Coefficient bounds give the two order conditions of the initial clause: for a map to the
Laurent coefficients with known coefficients, the elements with no coefficient below `s` have
order at least `s`, and the center units cancel the initial Fourier constants. -/
theorem iritaniInitialFiltration (r : ℕ) (hr : 2 ≤ r)
    (L : LaurentGradedCompletionData ℂ 2 (if Even (r : ℤ) then -2 else -1))
    {A ι : Type} (ρ : A → L.1) (c : A → ℕ → ℤ → ℂ)
    (hc : ∀ x m k, L.2.2.2.2.1.2.2 m k (ρ x) = c x m k)
    (u : ι → A) (v : Fin (r - 1) → A) (lam : Fin (r - 1) → L.1)
    (hlam : ∀ j, lam j = (fourierInitialScalars r j.val hr L).1) (s t : ℤ)
    (hu : ∀ l m k, k < s → c (u l) m k = 0)
    (hv : ∀ j m k, c (v j) m k =
      if m = 0 ∧ (ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℤ) / ((r - 1 : ℕ) : ℤ) ∣ k then
        if k / ((ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℤ) / ((r - 1 : ℕ) : ℤ)) = -1 then
          -(((r - 1 : ℕ) : ℂ)) * lambdaPhase r j.val else 0
      else 0) :
    letI : CommRing L.1 := L.2.1
    letI : Algebra ℂ L.1 := L.2.2.1
    (∀ l, ρ (u l) ∈ laurentOrderFiltration L s) ∧
      ∀ j, ρ (v j) + ((r : ℂ) - 1) • lam j ∈ laurentOrderFiltration L t := by
  letI : CommRing L.1 := L.2.1
  letI : Algebra ℂ L.1 := L.2.2.1
  constructor
  · intro l
    refine (mem_laurentOrderFiltration_iff L s (ρ (u l))).mpr fun m k hk => ?_
    rw [hc]
    exact hu l m k hk
  · intro j
    refine (mem_laurentOrderFiltration_iff L t (ρ (v j) + ((r : ℂ) - 1) • lam j)).mpr
      fun m k _ => ?_
    rw [map_add, map_smul, hc, hv, hlam]
    exact iritaniInitialScalarCancellation r j.val hr L m k

end HodgeAtoms
