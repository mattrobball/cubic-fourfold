module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api

public section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalClosed C] [MonoidalClosed D] (K : C ⥤ D) [K.Monoidal]

/-- The transport of a dual tensored with a coefficient is the tensor product of the transported
dual comparison into the unit and the coefficient map. -/
theorem dualTensorTransport_def {A H : C} {A' H' : D} (a : K.obj A ≅ A') (h : K.obj H ⟶ H') :
    dualTensorTransport K a h = Functor.OplaxMonoidal.δ K _ _ ≫
      (dualityTargetTransport K a (Functor.OplaxMonoidal.η K) ⊗ₘ h) := by
  rw [dualityTargetTransport_def, ← Category.assoc ((K.ihomComparison A).app _),
    ← monoidalInternalDualComparison_eq]
  rfl

end HodgeAtoms
