module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- An identification `φ^* ≅ 1` of module pullbacks along a ringed-topos endomorphism `φ`
whose right-adjoint mate agrees on underlying sheaves of sets with an invertible 2-morphism `e : φ ≅ id`
equals `modulePullbackTwoIso e ≪≫ modulePullbackIdIso`. -/
theorem eq_modulePullbackIdIso_of_mate
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R R)
    (e : Sheaf.RingedToposMorphism.Iso φ (Sheaf.RingedToposMorphism.id R))
    (θ : Sheaf.modulePullback R R φ ≅ 𝟭 _)
    (h : ∀ M : SheafOfModules.{w} (ringCatSheaf R),
      (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R R φ)
          Adjunction.id θ.symm).hom.app M) =
        e.toGeometricIso.beta.hom.app ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj M)) :
    θ = Sheaf.modulePullbackTwoIso.{w} e ≪≫ Sheaf.modulePullbackIdIso R := by
  have hmate :
      (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R R φ) Adjunction.id
        (Sheaf.modulePullbackTwoIso.{w} e ≪≫ Sheaf.modulePullbackIdIso R).symm).hom =
      (Sheaf.moduleDirectImageTwoIso e).inv ≫ (Sheaf.moduleDirectImageIdIso R).hom := by
    rw [conjugateIsoEquiv_apply_hom, Iso.symm_hom, Iso.trans_inv,
      ← conjugateEquiv_comp (Sheaf.modulePullbackDirectImageAdjunction R R φ)
        (Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
        Adjunction.id]
    have h₁ : conjugateEquiv (Sheaf.modulePullbackDirectImageAdjunction R R φ)
        (Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
        (Sheaf.modulePullbackTwoIso.{w} e).inv =
        (Sheaf.moduleDirectImageTwoIso e).inv := by
      rw [← conjugateIsoEquiv_apply_inv, Sheaf.modulePullbackTwoIso_def, Equiv.apply_symm_apply]
    have h₂ : conjugateEquiv
        (Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
        Adjunction.id (Sheaf.modulePullbackIdIso R).inv =
        (Sheaf.moduleDirectImageIdIso R).hom := by
      rw [Sheaf.modulePullbackIdIso_def]
      have hcomm := conjugateEquiv_comm
        (adj₁ := Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
        (adj₂ := Adjunction.id)
        (α := ((Sheaf.modulePullbackDirectImageAdjunction R R
          (Sheaf.RingedToposMorphism.id R)).leftAdjointIdIso (Sheaf.moduleDirectImageIdIso R)).inv)
        (β := ((Sheaf.modulePullbackDirectImageAdjunction R R
          (Sheaf.RingedToposMorphism.id R)).leftAdjointIdIso (Sheaf.moduleDirectImageIdIso R)).hom)
        ((Sheaf.modulePullbackDirectImageAdjunction R R
          (Sheaf.RingedToposMorphism.id R)).leftAdjointIdIso (Sheaf.moduleDirectImageIdIso R)).hom_inv_id
      rw [Adjunction.conjugateEquiv_leftAdjointIdIso_hom] at hcomm
      calc conjugateEquiv
            (Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
            Adjunction.id
            ((Sheaf.modulePullbackDirectImageAdjunction R R
              (Sheaf.RingedToposMorphism.id R)).leftAdjointIdIso (Sheaf.moduleDirectImageIdIso R)).inv
          = conjugateEquiv
              (Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
              Adjunction.id
              ((Sheaf.modulePullbackDirectImageAdjunction R R
                (Sheaf.RingedToposMorphism.id R)).leftAdjointIdIso (Sheaf.moduleDirectImageIdIso R)).inv ≫
              ((Sheaf.moduleDirectImageIdIso R).inv ≫ (Sheaf.moduleDirectImageIdIso R).hom) := by
            rw [Iso.inv_hom_id, Category.comp_id]
        _ = (conjugateEquiv
              (Sheaf.modulePullbackDirectImageAdjunction R R (Sheaf.RingedToposMorphism.id R))
              Adjunction.id
              ((Sheaf.modulePullbackDirectImageAdjunction R R
                (Sheaf.RingedToposMorphism.id R)).leftAdjointIdIso (Sheaf.moduleDirectImageIdIso R)).inv ≫
              (Sheaf.moduleDirectImageIdIso R).inv) ≫ (Sheaf.moduleDirectImageIdIso R).hom := by
            rw [Category.assoc]
        _ = (Sheaf.moduleDirectImageIdIso R).hom := by
            rw [hcomm, Category.id_comp]
    rw [h₁, h₂]
  apply Iso.symm_bijective.injective
  apply (conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R R φ) Adjunction.id).injective
  apply Iso.ext
  rw [hmate]
  apply NatTrans.ext
  funext M
  apply (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).map_injective
  refine (h M).trans ?_
  rw [NatTrans.comp_app, Functor.map_comp,
    Sheaf.moduleDirectImageTwoIso_inv_app_underlying,
    Sheaf.moduleDirectImageIdIso_hom_app_underlying]
  exact (Category.comp_id _).symm

end HodgeAtoms
