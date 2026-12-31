module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_right_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5.api.totalPullbackTwoMorphismComparison_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] _root_.Child1

universe w

variable {C C₁ C' E F : Type w}
  [SmallCategory C] [SmallCategory C₁] [SmallCategory C'] [SmallCategory E] [SmallCategory F]
  {J0 : GrothendieckTopology C} {J1 : GrothendieckTopology C₁} {J2 : GrothendieckTopology C'} {J3 : GrothendieckTopology E} {J4 : GrothendieckTopology F}
  {R : Sheaf J0 CommRingCat.{w}}
  {R₁ : Sheaf J1 CommRingCat.{w}}
  {R' : Sheaf J2 CommRingCat.{w}}
  {M : Sheaf J3 CommRingCat.{w}}
  {B : Sheaf J4 CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf M))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- Projection-square and identity-factor comparisons for the second half of the augmentation cell. -/
@[blueprint "derived_pullback_paste_projection"]
theorem derivedPullbackPasteProjection
    (a : RingedToposMorphism R R₁) (εm : RingedToposMorphism R₁ M)
    (ε' : RingedToposMorphism R' B) (η : RingedToposMorphism R₁ R')
    (η₀ : RingedToposMorphism R R') (π : RingedToposMorphism M B)
    [(modulePullback R₁ R' η).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R₁ R' η).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R' η₀).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' η₀).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R' (a.comp η)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R' (a.comp η)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R R₁ a).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R R₁ a).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : RingedToposMorphism.Iso (εm.comp π) (η.comp ε'))
    (α : RingedToposMorphism.Iso η₀ (a.comp η)) :
    let La := ringedToposTotalLeftPullback.{w} R R₁ a
    let Lπ := ringedToposTotalLeftPullback.{w} M B π
    let Lε' := ringedToposTotalLeftPullback.{w} R' B ε'
    let compareEta := totalPullbackTwoMorphismComparison.{w} α ≪≫
      totalPullbackCompositionComparison.{w} a η
    let eSquare := ringedToposDerivedPullbackSquareIso.{w} εm ε' η π e
    let middle := ringedToposPastedPullbackComp.{w} a εm (a.comp εm)
      (RingedToposMorphism.Iso.refl (a.comp εm))
    let expandEta := Functor.isoWhiskerRight compareEta Lε'
    let associateSource := Functor.associator La (ringedToposTotalLeftPullback.{w} R₁ R' η) Lε'
    let whiskerSquare := Functor.isoWhiskerLeft La eSquare
    let associateTarget := (Functor.associator La (ringedToposTotalLeftPullback.{w} R₁ M εm) Lπ).symm
    let collapseMiddle := Functor.isoWhiskerRight middle Lπ
    ∃ c : RingedToposMorphism.Iso ((a.comp εm).comp π) (η₀.comp ε'),
      c.toGeometricIso.alpha =
        Functor.associator a.geometric.L εm.geometric.L π.geometric.L ≪≫
          Functor.isoWhiskerLeft a.geometric.L e.toGeometricIso.alpha ≪≫
          (Functor.associator a.geometric.L η.geometric.L ε'.geometric.L).symm ≪≫
          Functor.isoWhiskerRight α.toGeometricIso.alpha.symm ε'.geometric.L ∧
      ringedToposDerivedPullbackSquareIso.{w} (a.comp εm) ε' η₀ π c =
        expandEta ≪≫ associateSource ≪≫ whiskerSquare ≪≫ associateTarget ≪≫ collapseMiddle := by
  -- Mirror of the sibling factorization proof (h181, `derivedPullbackPasteFactorization`),
  -- with orientation reversed: reuse its hTrefl, hPmid and hAssocC arguments.
  -- Instances for every morphism involved, chosen as in the definitions of
  -- `ringedToposPastedPullbackComp` and `ringedToposDerivedPullbackSquareIso`.
  have hA := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R₁) a
  letI := hA.choose
  letI := hA.choose_spec
  have hEm := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R₁) (S := M) εm
  letI := hEm.choose
  letI := hEm.choose_spec
  have hEp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R') (S := B) ε'
  letI := hEp.choose
  letI := hEp.choose_spec
  have hEta := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R₁) (S := R') η
  letI := hEta.choose
  letI := hEta.choose_spec
  have hEta0 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R') η₀
  letI := hEta0.choose
  letI := hEta0.choose_spec
  have hPi := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := M) (S := B) π
  letI := hPi.choose
  letI := hPi.choose_spec
  have hEmPi := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R₁) (S := B) (εm.comp π)
  letI := hEmPi.choose
  letI := hEmPi.choose_spec
  have hEtaEp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R₁) (S := B) (η.comp ε')
  letI := hEtaEp.choose
  letI := hEtaEp.choose_spec
  have hAEm := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := M) (a.comp εm)
  letI := hAEm.choose
  letI := hAEm.choose_spec
  have hAEta := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R') (a.comp η)
  letI := hAEta.choose
  letI := hAEta.choose_spec
  have hAEmPi := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) ((a.comp εm).comp π)
  letI := hAEmPi.choose
  letI := hAEmPi.choose_spec
  have hEta0Ep := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) (η₀.comp ε')
  letI := hEta0Ep.choose
  letI := hEta0Ep.choose_spec
  have hAEmPi2 := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) (a.comp (εm.comp π))
  letI := hAEmPi2.choose
  letI := hAEmPi2.choose_spec
  have hAEtaEp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) (a.comp (η.comp ε'))
  letI := hAEtaEp.choose
  letI := hAEtaEp.choose_spec
  have hAEtaEpP := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) ((a.comp η).comp ε')
  letI := hAEtaEpP.choose
  letI := hAEtaEpP.choose_spec
  -- Ringed whiskerings from `modulePullback_coherence`.
  obtain ⟨we, hwe_alpha, -⟩ :=
    (modulePullback_coherence.2.2.2.2 a a (εm.comp π) (η.comp ε')).2 e
  obtain ⟨wα, hwα_alpha, -⟩ :=
    (modulePullback_coherence.2.2.2.2 η₀ (a.comp η) ε' ε').1 α
  set assocInvB := ringedToposIsoSymm (RingedToposMorphism.associator a η ε') with hassocInvBDef
  set wαInv := ringedToposIsoSymm wα with hwαInvDef
  set c : RingedToposMorphism.Iso ((a.comp εm).comp π) (η₀.comp ε') :=
    (RingedToposMorphism.associator a εm π).trans (we.trans (assocInvB.trans wαInv)) with hcDef
  have hassocA_alpha :
      (RingedToposMorphism.associator a εm π).toGeometricIso.alpha =
        Functor.associator a.geometric.L εm.geometric.L π.geometric.L := rfl
  have hassocB_alpha :
      (RingedToposMorphism.associator a η ε').toGeometricIso.alpha =
        Functor.associator a.geometric.L η.geometric.L ε'.geometric.L := rfl
  refine ⟨c, ?_, ?_⟩
  · simp only [hcDef, RingedToposMorphism.Iso.trans_alpha, hwe_alpha, hwα_alpha,
      hassocInvBDef, hwαInvDef, ringedToposIsoSymm_alpha, hassocA_alpha, hassocB_alpha,
      Iso.trans_assoc, Functor.isoWhiskerRight_symm]
  · -- The two-morphism comparison of an identity cell is the identity.
    have hTrefl : ∀ {C D : Type w} [Category.{w} C] [Category.{w} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
        (f : RingedToposMorphism R S)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.Iso.refl f) = Iso.refl _ := by
      intro C D _ _ J K _ _ _ _ _ _ R S f _ _ _ _
      have hα : (RingedToposMorphism.Iso.refl f).toGeometricIso.alpha =
          Iso.refl f.geometric.L := rfl
      have htrans : (RingedToposMorphism.Iso.refl f).trans
            (RingedToposMorphism.Iso.refl f) =
          RingedToposMorphism.Iso.refl f := by
        apply RingedToposMorphism.Iso.eq_of_alpha_eq
        simp only [RingedToposMorphism.Iso.trans_alpha, hα, Iso.self_symm_id_assoc,
          Iso.refl_trans]
      have h := totalPullbackTwoMorphismComparison_trans.{w}
        (RingedToposMorphism.Iso.refl f) (RingedToposMorphism.Iso.refl f)
      rw [htrans] at h
      have h2 := congrArg
        (fun i => i ≪≫ (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.Iso.refl f)).symm) h
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl, Iso.refl_trans] using h2.symm
    -- Expansion of the identity-factor pasted pullback comparison.
    have hPmid : ringedToposPastedPullbackComp a εm (a.comp εm)
          (RingedToposMorphism.Iso.refl (a.comp εm)) =
        (totalPullbackCompositionComparison.{w} a εm).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w}
            (RingedToposMorphism.Iso.refl (a.comp εm))).symm := by
      have hinv := ringedToposPastedPullbackComp_inv a εm (a.comp εm)
        (RingedToposMorphism.Iso.refl (a.comp εm))
      have hsymm : (ringedToposPastedPullbackComp a εm (a.comp εm)
            (RingedToposMorphism.Iso.refl (a.comp εm))).symm =
          totalPullbackTwoMorphismComparison.{w}
              (RingedToposMorphism.Iso.refl (a.comp εm)) ≪≫
            totalPullbackCompositionComparison.{w} a εm := by
        apply Iso.ext
        simp only [Iso.symm_hom, Iso.trans_hom]
        exact hinv
      have h2 := congrArg Iso.symm hsymm
      simpa only [Iso.symm_symm_eq, Iso.trans_symm] using h2
    -- Expansions of the derived pullback square isomorphisms.
    have hSc : ringedToposDerivedPullbackSquareIso (a.comp εm) ε' η₀ π c =
        (totalPullbackCompositionComparison.{w} η₀ ε').symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} c).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π := by
      simp only [ringedToposDerivedPullbackSquareIso]
    have hSe : ringedToposDerivedPullbackSquareIso εm ε' η π e =
        (totalPullbackCompositionComparison.{w} η ε').symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} e).symm ≪≫
          totalPullbackCompositionComparison.{w} εm π := by
      simp only [ringedToposDerivedPullbackSquareIso]
    -- The comparisons of the two inverse ringed cells.
    have hTassocInvB : totalPullbackTwoMorphismComparison.{w} assocInvB =
        (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator a η ε')).symm := by
      have hreflα : (RingedToposMorphism.Iso.refl ((a.comp η).comp ε')).toGeometricIso.alpha =
          Iso.refl ((a.comp η).comp ε').geometric.L := rfl
      have hAssocTrans : (RingedToposMorphism.associator a η ε').trans assocInvB =
          RingedToposMorphism.Iso.refl ((a.comp η).comp ε') := by
        apply RingedToposMorphism.Iso.eq_of_alpha_eq
        simp only [RingedToposMorphism.Iso.trans_alpha, hassocInvBDef,
          ringedToposIsoSymm_alpha, hassocB_alpha, hreflα, Iso.self_symm_id]
      have h := totalPullbackTwoMorphismComparison_trans.{w}
        (RingedToposMorphism.associator a η ε') assocInvB
      rw [hAssocTrans, hTrefl] at h
      have h2 := congrArg
        (fun i => (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator a η ε')).symm ≪≫ i) h
      simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans, Iso.trans_refl] using h2.symm
    have hTwαInv : totalPullbackTwoMorphismComparison.{w} wαInv =
        (totalPullbackTwoMorphismComparison.{w} wα).symm := by
      have hreflα : (RingedToposMorphism.Iso.refl (η₀.comp ε')).toGeometricIso.alpha =
          Iso.refl (η₀.comp ε').geometric.L := rfl
      have hTrans : wα.trans wαInv =
          RingedToposMorphism.Iso.refl (η₀.comp ε') := by
        apply RingedToposMorphism.Iso.eq_of_alpha_eq
        simp only [RingedToposMorphism.Iso.trans_alpha, hwαInvDef,
          ringedToposIsoSymm_alpha, hreflα, Iso.self_symm_id]
      have h := totalPullbackTwoMorphismComparison_trans.{w} wα wαInv
      rw [hTrans, hTrefl] at h
      have h2 := congrArg
        (fun i => (totalPullbackTwoMorphismComparison.{w} wα).symm ≪≫ i) h
      simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans, Iso.trans_refl] using h2.symm
    have hTc : totalPullbackTwoMorphismComparison.{w} c =
        totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π) ≪≫
          totalPullbackTwoMorphismComparison.{w} we ≪≫
          totalPullbackTwoMorphismComparison.{w} assocInvB ≪≫
          totalPullbackTwoMorphismComparison.{w} wαInv := by
      rw [hcDef, totalPullbackTwoMorphismComparison_trans.{w},
        totalPullbackTwoMorphismComparison_trans.{w},
        totalPullbackTwoMorphismComparison_trans.{w}]
    -- Associativity of the composition comparisons, from coherence, for both triples.
    have hAssocC2 : totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator a η ε') ≪≫
          totalPullbackCompositionComparison.{w} a (η.comp ε') ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackCompositionComparison.{w} η ε') =
        totalPullbackCompositionComparison.{w} (a.comp η) ε' ≪≫
          Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a η)
            (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
          Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
            (ringedToposTotalLeftPullback.{w} R₁ R' η) (ringedToposTotalLeftPullback.{w} R' B ε') := by
      have hspecAssoc := (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec).2.2.2.1 a η ε'
      have htwoAssoc : (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose)
            (RingedToposMorphism.associator a η ε') =
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a η ε') := by
        rw [totalPullbackTwoMorphismComparison_eq.{w}]
        exact (totalPullbackTwoMorphismComparison_existsUnique.{w} _).choose_spec.2 _
          ((ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec).2.2.1 _)
      rw [htwoAssoc] at hspecAssoc
      exact hspecAssoc
    have hAssocC1 : totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator a εm π) ≪≫
          totalPullbackCompositionComparison.{w} a (εm.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackCompositionComparison.{w} εm π) =
        totalPullbackCompositionComparison.{w} (a.comp εm) π ≪≫
          Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a εm)
            (ringedToposTotalLeftPullback.{w} M B π) ≪≫
          Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
            (ringedToposTotalLeftPullback.{w} R₁ M εm) (ringedToposTotalLeftPullback.{w} M B π) := by
      have hspecAssoc := (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec).2.2.2.1 a εm π
      have htwoAssoc : (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose)
            (RingedToposMorphism.associator a εm π) =
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π) := by
        rw [totalPullbackTwoMorphismComparison_eq.{w}]
        exact (totalPullbackTwoMorphismComparison_existsUnique.{w} _).choose_spec.2 _
          ((ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec).2.2.1 _)
      rw [htwoAssoc] at hspecAssoc
      exact hspecAssoc
    -- Naturality in the two arguments.
    have hNatRwe : totalPullbackTwoMorphismComparison.{w} we ≪≫
          totalPullbackCompositionComparison.{w} a (η.comp ε') =
        totalPullbackCompositionComparison.{w} a (εm.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackTwoMorphismComparison.{w} e) :=
      totalPullbackCompositionComparison_right_naturality a e we hwe_alpha
    have hNatLwα : totalPullbackTwoMorphismComparison.{w} wα ≪≫
          totalPullbackCompositionComparison.{w} (a.comp η) ε' =
        totalPullbackCompositionComparison.{w} η₀ ε' ≪≫
          Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} α)
            (ringedToposTotalLeftPullback.{w} R' B ε') :=
      totalPullbackCompositionComparison_left_naturality ε' α wα hwα_alpha
    -- Steps: NatL for wα, AssocC2 precomposed, NatR for we inverted, AssocC1 inverted.
    have hStep1 : (totalPullbackCompositionComparison.{w} η₀ ε').symm ≪≫
          totalPullbackTwoMorphismComparison.{w} wα =
        Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} α)
          (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
          (totalPullbackCompositionComparison.{w} (a.comp η) ε').symm := by
      have h1 := congrArg (fun i => (totalPullbackCompositionComparison.{w} η₀ ε').symm ≪≫ i) hNatLwα
      have h2 : (totalPullbackCompositionComparison.{w} η₀ ε').symm ≪≫
            totalPullbackTwoMorphismComparison.{w} wα ≪≫
            totalPullbackCompositionComparison.{w} (a.comp η) ε' =
          Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} α)
            (ringedToposTotalLeftPullback.{w} R' B ε') := by
        simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using h1
      have h3 := congrArg (fun i => i ≪≫
        (totalPullbackCompositionComparison.{w} (a.comp η) ε').symm) h2
      simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3
    have hStep2 : (totalPullbackCompositionComparison.{w} (a.comp η) ε').symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a η ε') ≪≫
          totalPullbackCompositionComparison.{w} a (η.comp ε') ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackCompositionComparison.{w} η ε') =
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a η)
            (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
          Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
            (ringedToposTotalLeftPullback.{w} R₁ R' η) (ringedToposTotalLeftPullback.{w} R' B ε') := by
      have h := congrArg (fun i => (totalPullbackCompositionComparison.{w} (a.comp η) ε').symm ≪≫ i)
        hAssocC2
      simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using h
    have hStepWe : (totalPullbackCompositionComparison.{w} a (η.comp ε')).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm =
        (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
          (totalPullbackTwoMorphismComparison.{w} e)).symm ≪≫
          (totalPullbackCompositionComparison.{w} a (εm.comp π)).symm := by
      have h := congrArg Iso.symm hNatRwe
      simpa only [Iso.trans_symm] using h
    have hStepAssoc1 : (totalPullbackCompositionComparison.{w} a (εm.comp π)).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π =
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackCompositionComparison.{w} εm π) ≪≫
          (Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
            (ringedToposTotalLeftPullback.{w} R₁ M εm) (ringedToposTotalLeftPullback.{w} M B π)).symm ≪≫
          (Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a εm)
            (ringedToposTotalLeftPullback.{w} M B π)).symm := by
      have hinv : (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
              (totalPullbackCompositionComparison.{w} εm π)).symm ≪≫
            (totalPullbackCompositionComparison.{w} a (εm.comp π)).symm ≪≫
            (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm =
          (Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
              (ringedToposTotalLeftPullback.{w} R₁ M εm) (ringedToposTotalLeftPullback.{w} M B π)).symm ≪≫
            (Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a εm)
              (ringedToposTotalLeftPullback.{w} M B π)).symm ≪≫
            (totalPullbackCompositionComparison.{w} (a.comp εm) π).symm := by
        have h := congrArg Iso.symm hAssocC1
        simpa only [Iso.trans_symm, Iso.trans_assoc] using h
      have hmid : (totalPullbackCompositionComparison.{w} a (εm.comp π)).symm ≪≫
            (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm =
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
              (totalPullbackCompositionComparison.{w} εm π) ≪≫
            (Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
              (ringedToposTotalLeftPullback.{w} R₁ M εm) (ringedToposTotalLeftPullback.{w} M B π)).symm ≪≫
            (Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a εm)
              (ringedToposTotalLeftPullback.{w} M B π)).symm ≪≫
            (totalPullbackCompositionComparison.{w} (a.comp εm) π).symm := by
        have h := congrArg (fun i => Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
          (totalPullbackCompositionComparison.{w} εm π) ≪≫ i) hinv
        simpa only [← Iso.trans_assoc, Iso.self_symm_id, Iso.refl_trans] using h
      have h := congrArg (fun i => i ≪≫ totalPullbackCompositionComparison.{w} (a.comp εm) π) hmid
      simpa only [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl] using h
    -- Ternary forms of the first steps, with the remaining tail explicit.
    have hEq1 : (totalPullbackCompositionComparison.{w} η₀ ε').symm ≪≫
          totalPullbackTwoMorphismComparison.{w} wα ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a η ε') ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π =
        Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} α)
            (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
          (totalPullbackCompositionComparison.{w} (a.comp η) ε').symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a η ε') ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π := by
      have h := congrArg (fun i => i ≪≫
        (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a η ε') ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π)) hStep1
      simpa only [Iso.trans_assoc] using h
    have hEq2 : (totalPullbackCompositionComparison.{w} (a.comp η) ε').symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a η ε') ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π =
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} a η)
            (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
          Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
            (ringedToposTotalLeftPullback.{w} R₁ R' η) (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackCompositionComparison.{w} η ε')).symm ≪≫
          (totalPullbackCompositionComparison.{w} a (η.comp ε')).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π := by
      have h := congrArg (fun i => i ≪≫
        ((Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackCompositionComparison.{w} η ε')).symm ≪≫
          (totalPullbackCompositionComparison.{w} a (η.comp ε')).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π)) hStep2
      simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc] using h
    have hEq3 : (totalPullbackCompositionComparison.{w} a (η.comp ε')).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π =
        (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
            (totalPullbackTwoMorphismComparison.{w} e)).symm ≪≫
          (totalPullbackCompositionComparison.{w} a (εm.comp π)).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π := by
      have h := congrArg (fun i => i ≪≫
        ((totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator a εm π)).symm ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π)) hStepWe
      simpa only [Iso.trans_assoc] using h
    -- Assemble.
    show ringedToposDerivedPullbackSquareIso (a.comp εm) ε' η₀ π c =
      Functor.isoWhiskerRight
          (totalPullbackTwoMorphismComparison.{w} α ≪≫
            totalPullbackCompositionComparison.{w} a η)
          (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
        Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
          (ringedToposTotalLeftPullback.{w} R₁ R' η) (ringedToposTotalLeftPullback.{w} R' B ε') ≪≫
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R R₁ a)
          (ringedToposDerivedPullbackSquareIso εm ε' η π e) ≪≫
        (Functor.associator (ringedToposTotalLeftPullback.{w} R R₁ a)
          (ringedToposTotalLeftPullback.{w} R₁ M εm) (ringedToposTotalLeftPullback.{w} M B π)).symm ≪≫
        Functor.isoWhiskerRight (ringedToposPastedPullbackComp a εm (a.comp εm)
            (RingedToposMorphism.Iso.refl (a.comp εm)))
          (ringedToposTotalLeftPullback.{w} M B π)
    rw [hSc, hPmid, hSe, hTc, hTassocInvB, hTwαInv]
    simp only [hTrefl, Iso.symm_symm_eq, Iso.trans_symm, Functor.isoWhiskerRight_trans,
      Functor.isoWhiskerLeft_trans, Functor.isoWhiskerRight_refl, Functor.isoWhiskerLeft_refl,
      ← Functor.isoWhiskerRight_symm, ← Functor.isoWhiskerLeft_symm, Iso.trans_assoc,
      Iso.self_symm_id_assoc, Iso.refl_trans, Iso.refl_symm, Iso.trans_refl]
    rw [hEq1, hEq2, hEq3, hStepAssoc1]

end HodgeAtoms.Stack
