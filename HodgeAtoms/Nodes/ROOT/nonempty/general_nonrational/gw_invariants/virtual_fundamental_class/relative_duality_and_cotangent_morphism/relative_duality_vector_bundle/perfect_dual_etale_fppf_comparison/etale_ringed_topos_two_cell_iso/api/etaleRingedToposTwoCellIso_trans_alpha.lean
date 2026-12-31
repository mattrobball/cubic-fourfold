module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The inverse-image part of the étale ringed-topos two-cell comparison of a
vertical composite of four invertible 2-cells is the composite of the
inverse-image parts. -/
theorem etaleRingedToposTwoCellIso_trans_alpha
    {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f0 f1 f2 f3 f4 : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (γ1 : f0 ≅ f1) (γ2 : f1 ≅ f2) (γ3 : f2 ≅ f3) (γ4 : f3 ≅ f4) :
    (etaleRingedToposTwoCellIso hX hY (γ1 ≪≫ γ2 ≪≫ γ3 ≪≫ γ4)).toGeometricIso.alpha =
      (etaleRingedToposTwoCellIso hX hY γ1).toGeometricIso.alpha ≪≫
        (etaleRingedToposTwoCellIso hX hY γ2).toGeometricIso.alpha ≪≫
        (etaleRingedToposTwoCellIso hX hY γ3).toGeometricIso.alpha ≪≫
        (etaleRingedToposTwoCellIso hX hY γ4).toGeometricIso.alpha := by
  simp only [etaleRingedToposTwoCellIso_trans,
    Sheaf.RingedToposMorphism.Iso.trans_alpha, Iso.trans_assoc]

end HodgeAtoms.Stack
