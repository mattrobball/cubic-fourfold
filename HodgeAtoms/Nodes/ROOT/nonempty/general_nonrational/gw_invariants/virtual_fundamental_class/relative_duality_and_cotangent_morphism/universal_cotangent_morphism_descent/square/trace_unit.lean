module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

/-- In tensor unit coordinates the structure sheaf pullback is the inverse unit constraint. -/
theorem etaleStructureSheafPullback_tensorUnit
    {M T : StackInGroupoids.{0}} (g : StackInGroupoids.Hom T M)
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) :
    let G := dmStackDerivedPullback g hM hT
    letI : G.Monoidal :=
      (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)).toMonoidal
    G.map (etaleDerivedTensorUnitIso M).hom ≫ etaleStructureSheafPullback g hM hT ≫
      (etaleDerivedTensorUnitIso T).inv = (Functor.Monoidal.εIso G).inv := by
  let G := dmStackDerivedPullback g hM hT
  let _ : G.Monoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)).toMonoidal
  have h : etaleStructureSheafPullback g hM hT =
      G.map (etaleDerivedTensorUnitIso M).inv ≫ (Functor.Monoidal.εIso G).inv ≫
        (etaleDerivedTensorUnitIso T).hom := by
    rw [etaleStructureSheafPullback_def, etaleDerivedTensorUnitIso_eq,
      etaleDerivedTensorUnitIso_eq]
    exact (totalLeftPullback_η_single _ _ (inducedEtaleRingedToposMorphism g hM hT)).symm
  dsimp only
  rw [h, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_map_assoc]

end HodgeAtoms.Stack
