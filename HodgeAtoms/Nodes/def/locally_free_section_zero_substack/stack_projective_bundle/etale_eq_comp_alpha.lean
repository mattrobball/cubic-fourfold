module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For Deligne–Mumford stacks `X`, `Y` and `Z`, a morphism `p : Y → X` and
equal morphisms `φ ψ : Z → Y`, transporting the second factor of a composition
comparison along the equality commutes with whiskering, at the level of
inverse-image parts. -/
theorem etaleEqCompAlpha {X Y Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X)
    {φ ψ : StackInGroupoids.Hom Z Y}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (h : φ = ψ) :
    (etaleRingedToposCompositionIso p φ hX hY hZ).toGeometricIso.alpha ≪≫
        Functor.isoWhiskerLeft (inducedEtaleRingedToposMorphism p hX hY).geometric.L
          (eqToIso (congrArg
            (fun θ : StackInGroupoids.Hom Z Y =>
              (inducedEtaleRingedToposMorphism θ hY hZ).geometric.L) h)) =
      (etaleRingedToposTwoCellIso hX hZ
        (eqToIso (congrArg (fun θ : StackInGroupoids.Hom Z Y => θ.vcomp p) h))).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso p ψ hX hY hZ).toGeometricIso.alpha := by
  subst h
  rw [etaleRingedToposTwoCellIso_eqToIso_alpha]
  simp
  exact Iso.trans_refl _

end HodgeAtoms.Stack
