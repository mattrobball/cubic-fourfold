module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_open_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_beta_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_transpose_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The ringed-topos change-of-topology square, characterized by its action on
sections over Zariski opens. -/
@[blueprint "scheme_etale_zariski_ringed_square"]
theorem schemeEtaleZariskiRingedSquare {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let c := Classical.choose (schemeEtaleZariskiOpenPullback f)
    let e : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let chartX := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let Gₓ := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
      chartX.v chartX.isEtale
    let O := Opens.map f.base ⋙ Gₓ
    let K := etaleTopology (schemeStack X).toSchPseudofunctor
    ∃ a : RingedToposMorphism.Iso (RingedToposMorphism.comp fZ εX)
        (RingedToposMorphism.comp εS fE),
      ∀ (F : Sheaf K (Type (u + 1))) (U : AsSmall.{u + 1} S.Opens)
        (x : F.obj.obj (op (O.obj (e.inverse.obj U)))),
        (a.toGeometricIso.beta.hom.app F).hom.app (op U) x =
          ObjectProperty.homMk ((c.hom.app (e.inverse.obj U)) ≫
            yonedaEquiv.symm x) := by
  intro hX hS fZ fE εX εS c e chartX Gₓ O K
  obtain ⟨b, hb⟩ := schemeEtaleZariskiBetaIso f
  have h := schemeEtaleZariskiTransposeEq f b hb
  obtain ⟨δ, hδ⟩ := HodgeAtoms.Stack.ringedSquare_of_transpose_eq
    (RingedToposMorphism.comp fZ εX) (RingedToposMorphism.comp εS fE) b h
  exact ⟨δ, fun F U x => by rw [hδ]; exact hb F U x⟩

end HodgeAtoms.SchemeEtaleZariski
