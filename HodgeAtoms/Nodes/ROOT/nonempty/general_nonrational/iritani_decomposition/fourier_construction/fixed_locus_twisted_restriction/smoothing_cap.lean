module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_cap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.taut_twisting_etale_iso_dual_pullback.stack_finite_locally_free_dual_tensor_unit_carrier_iso
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.biprod
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_final
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- The smoothing tangent line is dual to the tensor of the two marked
cotangent lines. Its localized Euler cap is minus the sum of their caps. -/
theorem bigJFixed_smoothing_cap {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r)
    (V U S : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
    (hv : ∀ x, ∀ t : x.base, (V.pullback x).rank t = 1)
    (hu : ∀ x, ∀ t : x.base, (U.pullback x).rank t = 1)
    (hs : ∀ x, ∀ t : x.base, (S.pullback x).rank t = 1)
    (iso : S.carrier ≅ (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor V U)).carrier) :
    localizedEquivariantChernCap X S 1 =
      -localizedEquivariantChernCap X V 1 - localizedEquivariantChernCap X U 1 := by
  have tensor (M N : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X)
      (hm : ∀ x, ∀ t : x.base, (M.pullback x).rank t = 1)
      (hn : ∀ x, ∀ t : x.base, (N.pullback x).rank t = 1) :
      localizedEquivariantChernCap X (stackFiniteLocallyFree_tensor M N) 1 =
        localizedEquivariantChernCap X M 1 + localizedEquivariantChernCap X N 1 := by
    rw [localizedEquivariantChernCap_tensor_line X M N 1 hm hn, Finset.sum_range_succ,
      Finset.sum_range_one, localizedEquivariantChernCap_zero X M 1 hm]
    simp [add_comm]
  let T := stackFiniteLocallyFree_tensor V U
  have ht := stackFiniteLocallyFree_tensor_rank_one V U 1 hv hu
  have hd := stackFiniteLocallyFree_dual_rank T 1 ht
  obtain ⟨e⟩ := stackFiniteLocallyFree_dual_tensor_unit_carrierIso T ht
  have h := localizedEquivariantChernCap_iso_unit X _
    (stackFiniteLocallyFree_tensor_rank_one _ T 1 hd ht) e
  rw [tensor _ T hd ht] at h
  rw [localizedEquivariantChernCap_eq_of_carrierIso X _ _ 1 hs hd iso,
    eq_neg_of_add_eq_zero_left h, tensor V U hv hu, neg_add, sub_eq_add_neg]

end HodgeAtoms.Stack
