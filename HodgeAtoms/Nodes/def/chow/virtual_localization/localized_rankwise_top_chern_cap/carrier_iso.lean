module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chern_cap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two constant-rank `StackFiniteLocallyFreeModule`s on `[X/T]` with isomorphic carriers have the
same localized equivariant Chern cap in every degree `j`. -/
theorem localizedEquivariantChernCap_eq_of_carrierIso {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (A B : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (s : ℕ)
    (rankA : ∀ x, ∀ t : x.base, (A.pullback x).rank t = s)
    (rankB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = s)
    (e : A.carrier ≅ B.carrier) (j : ℕ) :
    localizedEquivariantChernCap X A j = localizedEquivariantChernCap X B j :=
  localizedEquivariantChernCap_eq_of_toEtale_iso X A B s rankA rankB
    (fun p => ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIso
      (stackFiniteLocallyFree_pullbackCarrierIso p e)⟩) j

end HodgeAtoms
