module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection.api
import HodgeAtoms.Nodes.Concepts.retraction_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.section_comp_eq_of_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_second_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_symm_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Two retractions `a`, `b` of `δ` whose composites with `q` are identified by a 2-cell
compatible with the retraction 2-cells induce sections that agree on the base structure map. -/
@[blueprint "structure_map_comp_dm_etale_structure_section_eq"]
theorem structureMap_comp_dmEtaleStructureSection_eq
    {W V D : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (hD : IsDeligneMumford D) (q : W.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (a b : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (wa : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor) (wb : δ ≫ b ≅ 𝟙 W.toSchPseudofunctor)
    (c : a ≫ q ≅ b ≫ q)
    (h : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) wa q =
      Pseudofunctor.StrongTrans.associator δ a q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ c ≪≫
          (Pseudofunctor.StrongTrans.associator δ b q).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) wb q) :
    (inducedEtaleRingedToposMorphism q hV hW).structureMap ≫
        dmEtaleStructureSection hW hD δ a wa =
      (inducedEtaleRingedToposMorphism q hV hW).structureMap ≫
        dmEtaleStructureSection hW hD δ b wb := by
  let Fq := inducedEtaleRingedToposMorphism q hV hW
  let Fδ := inducedEtaleRingedToposMorphism δ hD hW
  let Fa := inducedEtaleRingedToposMorphism a hW hD
  let Fb := inducedEtaleRingedToposMorphism b hW hD
  let I := etaleRingedToposIdentityIso W hW
  let β : RingedToposMorphism.Iso (Fq.comp Fa) (Fq.comp Fb) :=
    (ringedToposIsoSymm (etaleRingedToposCompositionIso q a hV hW hD)).trans
      ((etaleRingedToposTwoCellIso hV hD c).trans
        (etaleRingedToposCompositionIso q b hV hW hD))
  have pent : ∀ r : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor,
      (etaleRingedToposTwoCellIso hV hW
          (Pseudofunctor.StrongTrans.associator δ r q)).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso (r.vcomp q) δ hV hD hW).toGeometricIso.alpha ≪≫
          Functor.isoWhiskerRight
            (etaleRingedToposCompositionIso q r hV hW hD).toGeometricIso.alpha Fδ.geometric.L ≪≫
            (RingedToposMorphism.associator Fq (inducedEtaleRingedToposMorphism r hW hD)
              Fδ).toGeometricIso.alpha =
        (etaleRingedToposCompositionIso q (δ.vcomp r) hV hW hW).toGeometricIso.alpha ≪≫
          Functor.isoWhiskerLeft Fq.geometric.L
            (etaleRingedToposCompositionIso r δ hW hD hW).toGeometricIso.alpha := by
    intro r
    obtain ⟨e₁, e₂, he₁, he₂, hp⟩ :=
      etaleRingedToposComposition_pentagon hV hW hD hW q r δ
    have h1 := congrArg (fun t => t.toGeometricIso.alpha) hp
    simp only [RingedToposMorphism.Iso.trans_alpha, he₁, he₂] at h1
    exact h1
  have retr : ∀ (r : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      (w : δ ≫ r ≅ 𝟙 W.toSchPseudofunctor),
      (ringedToposCompWhiskerSecondIso Fq
          ((ringedToposIsoSymm (etaleRingedToposCompositionIso r δ hW hD hW)).trans
            ((etaleRingedToposTwoCellIso hW hW w).trans I))).toGeometricIso.alpha =
        (Functor.isoWhiskerLeft Fq.geometric.L
            (etaleRingedToposCompositionIso r δ hW hD hW).toGeometricIso.alpha).symm ≪≫
          Functor.isoWhiskerLeft Fq.geometric.L
              (etaleRingedToposTwoCellIso hW hW w).toGeometricIso.alpha ≪≫
            Functor.isoWhiskerLeft Fq.geometric.L I.toGeometricIso.alpha := by
    intro r w
    refine (ringedToposCompWhiskerSecondIso_alpha Fq _).trans ?_
    rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      ringedToposIsoSymm_alpha, Functor.isoWhiskerLeft_trans, Functor.isoWhiskerLeft_trans,
      Functor.isoWhiskerLeft_symm]
  have hβ : (ringedToposCompWhiskerFirstIso β Fδ).toGeometricIso.alpha =
      (Functor.isoWhiskerRight (etaleRingedToposCompositionIso q a hV hW hD).toGeometricIso.alpha
          Fδ.geometric.L).symm ≪≫
        Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hV hD c).toGeometricIso.alpha
            Fδ.geometric.L ≪≫
          Functor.isoWhiskerRight
            (etaleRingedToposCompositionIso q b hV hW hD).toGeometricIso.alpha
            Fδ.geometric.L := by
    refine (ringedToposCompWhiskerFirstIso_alpha β Fδ).trans ?_
    rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      ringedToposIsoSymm_alpha, Functor.isoWhiskerRight_trans, Functor.isoWhiskerRight_trans,
      Functor.isoWhiskerRight_symm]
  have hcells : (etaleRingedToposTwoCellIso hV hW
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) wa q)).toGeometricIso.alpha =
      (etaleRingedToposTwoCellIso hV hW
          (Pseudofunctor.StrongTrans.associator δ a q)).toGeometricIso.alpha ≪≫
        (etaleRingedToposTwoCellIso hV hW
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ c)).toGeometricIso.alpha ≪≫
          (etaleRingedToposTwoCellIso hV hW
              (Pseudofunctor.StrongTrans.associator δ b q)).toGeometricIso.alpha.symm ≪≫
            (etaleRingedToposTwoCellIso hV hW
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) wb
                q)).toGeometricIso.alpha := by
    rw [h, etaleRingedToposTwoCellIso_trans_alpha, etaleRingedToposTwoCellIso_symm_alpha]
  rw [dmEtaleStructureSection_eq, dmEtaleStructureSection_eq]
  refine structureSheafSection_comp_eq_of_compat Fq Fδ Fa Fb _ _ β ?_
  apply RingedToposMorphism.Iso.eq_of_alpha_eq
  exact retraction_pasting (pent a) (pent b)
    (etaleTwoCellWhiskerSecondComp_alpha hV hW hW q wa)
    (etaleTwoCellWhiskerSecondComp_alpha hV hW hW q wb)
    (etaleTwoCellWhiskerComp_alpha hV hD hW hW q b δ c) hcells (retr a wa) (retr b wb) hβ

end HodgeAtoms.Stack
