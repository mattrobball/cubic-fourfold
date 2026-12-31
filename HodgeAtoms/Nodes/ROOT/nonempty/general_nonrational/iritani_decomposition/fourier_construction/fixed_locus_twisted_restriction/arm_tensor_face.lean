module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_iso_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
/-- A tensor action respecting the coefficient and the line comparison
respects the tensor of these comparisons. -/
theorem bigJFixed_arm_tensor_face {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (K L : C ⥤ D) [K.Monoidal] [L.Monoidal]
    {A H : C} {B J : D} {α : K.obj A ⟶ L.obj A} {η : K.obj H ⟶ L.obj H}
    {w : K.obj (A ⊗ H) ⟶ L.obj (A ⊗ H)} {b : K.obj A ⟶ B} {c : L.obj A ⟶ B}
    {l : K.obj H ⟶ J} {r : L.obj H ⟶ J}
    (hw : Functor.LaxMonoidal.μ K A H ≫ w = (α ⊗ₘ η) ≫ Functor.LaxMonoidal.μ L A H)
    (hb : α ≫ c = b) (hl : η ≫ r = l) :
    w ≫ Functor.OplaxMonoidal.δ L A H ≫ (c ⊗ₘ r) =
      Functor.OplaxMonoidal.δ K A H ≫ (b ⊗ₘ l) := by
  rw [← cancel_epi (Functor.LaxMonoidal.μ K A H), ← Category.assoc, hw,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ_assoc,
    tensorHom_comp_tensorHom, hb, hl]
end HodgeAtoms.Stack
