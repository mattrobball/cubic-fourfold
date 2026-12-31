module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.jacobian_restriction_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.zero_restriction_map.api

public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A Jacobian-shaped map built from the restriction to `Q = b = 0` of a cone-bulk completion,
read on an algebra `A` equal to the completed algebra, stays bijective when the restriction is
replaced by a linear map `ρ` whose values are those of any function `r₀` equal at each point to
`coneBulkZeroRestrictionOfEq`. -/
theorem exists_linear_zeroRestriction_jacobian
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {GS : ℤ → Submodule R S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {A : AlgCat R} (h : A = coneBulkCompletedAlgebra data)
    (r₀ : A → S) (h₀ : ∀ x, r₀ x = coneBulkZeroRestrictionOfEq data h x)
    {JX JXt JZ : Type} [Fintype JXt] {m : ℕ}
    (DX : JX → JXt → A) (DZ : Fin m → JZ → JXt → A)
    (hbij : Function.Bijective (fun v : JXt → S =>
      ((fun i => ∑ α, coneBulkZeroRestriction data ((eqToIso h).toAlgEquiv (DX i α)) * v α,
        fun j l => ∑ α, coneBulkZeroRestriction data ((eqToIso h).toAlgEquiv (DZ j l α)) * v α) :
        (JX → S) × (Fin m → JZ → S)))) :
    ∃ ρ : A →ₗ[R] S, (∀ x, ρ x = r₀ x) ∧
      Function.Bijective (fun v : JXt → S =>
        ((fun i => ∑ α, ρ (DX i α) * v α, fun j l => ∑ α, ρ (DZ j l α) * v α) :
          (JX → S) × (Fin m → JZ → S))) :=
  exists_linearMap_jacobian_bijective
    ((coneBulkZeroRestriction data).comp (eqToIso h).toAlgEquiv.toLinearMap)
    (fun x => coneBulkZeroRestriction data ((eqToIso h).toAlgEquiv x)) r₀ (fun _ => rfl)
    (fun x => (h₀ x).trans (coneBulkZeroRestrictionOfEq_def data h x)) DX DZ hbij

end HodgeAtoms
