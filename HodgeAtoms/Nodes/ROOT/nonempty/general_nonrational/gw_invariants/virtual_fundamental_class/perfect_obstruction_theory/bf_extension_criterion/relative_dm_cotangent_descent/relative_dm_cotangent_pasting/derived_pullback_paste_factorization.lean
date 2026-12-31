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

variable {C C₁ D E F : Type w}
  [SmallCategory C] [SmallCategory C₁] [SmallCategory D] [SmallCategory E] [SmallCategory F]
  {J0 : GrothendieckTopology C} {J1 : GrothendieckTopology C₁} {J2 : GrothendieckTopology D} {J3 : GrothendieckTopology E} {J4 : GrothendieckTopology F}
  {R : Sheaf J0 CommRingCat.{w}}
  {R₁ : Sheaf J1 CommRingCat.{w}}
  {A : Sheaf J2 CommRingCat.{w}}
  {M : Sheaf J3 CommRingCat.{w}}
  {B : Sheaf J4 CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf M))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

set_option backward.isDefEq.respectTransparency false in
/-- Factorization and right-whiskering for the first half of the augmentation cell. -/
@[blueprint "derived_pullback_paste_factorization"]
theorem derivedPullbackPasteFactorization
    (ε : RingedToposMorphism R A) (a : RingedToposMorphism R R₁)
    (εm : RingedToposMorphism R₁ M) (p : RingedToposMorphism A M)
    (π : RingedToposMorphism M B) (q : RingedToposMorphism A B)
    (e : RingedToposMorphism.Iso (ε.comp p) (a.comp εm))
    (σ : RingedToposMorphism.Iso q (p.comp π)) :
    let Lπ := ringedToposTotalLeftPullback.{w} M B π
    let middle := ringedToposPastedPullbackComp.{w} a εm (a.comp εm)
      (RingedToposMorphism.Iso.refl (a.comp εm))
    let factor := ringedToposPastedPullbackComp.{w} p π q σ
    let eSquare := ringedToposDerivedPullbackSquareIso.{w} ε εm a p e
    let expandMiddle := Functor.isoWhiskerRight middle.symm Lπ
    let whiskerSquare := Functor.isoWhiskerRight eSquare Lπ
    let associateTarget := Functor.associator
      (ringedToposTotalLeftPullback.{w} R A ε) (ringedToposTotalLeftPullback.{w} A M p) Lπ
    let collapseFactor := Functor.isoWhiskerLeft (ringedToposTotalLeftPullback.{w} R A ε) factor
    ∃ c : RingedToposMorphism.Iso (ε.comp q) ((a.comp εm).comp π),
      c.toGeometricIso.alpha =
        Functor.isoWhiskerLeft ε.geometric.L σ.toGeometricIso.alpha ≪≫
          (Functor.associator ε.geometric.L p.geometric.L π.geometric.L).symm ≪≫
          Functor.isoWhiskerRight e.toGeometricIso.alpha π.geometric.L ∧
      ringedToposDerivedPullbackSquareIso.{w} ε π (a.comp εm) q c =
        expandMiddle ≪≫ whiskerSquare ≪≫ associateTarget ≪≫ collapseFactor := by
  -- Instances for every morphism involved, chosen as in the definitions of
  -- `ringedToposPastedPullbackComp` and `ringedToposDerivedPullbackSquareIso`.
  have hε := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := A) ε
  letI := hε.choose
  letI := hε.choose_spec
  have ha := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := R₁) a
  letI := ha.choose
  letI := ha.choose_spec
  have hεm := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R₁) (S := M) εm
  letI := hεm.choose
  letI := hεm.choose_spec
  have hp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := A) (S := M) p
  letI := hp.choose
  letI := hp.choose_spec
  have hπ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := M) (S := B) π
  letI := hπ.choose
  letI := hπ.choose_spec
  have hq := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := A) (S := B) q
  letI := hq.choose
  letI := hq.choose_spec
  have hεp := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := M) (ε.comp p)
  letI := hεp.choose
  letI := hεp.choose_spec
  have haεm := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := M) (a.comp εm)
  letI := haεm.choose
  letI := haεm.choose_spec
  have hpπ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := A) (S := B) (p.comp π)
  letI := hpπ.choose
  letI := hpπ.choose_spec
  have hεq := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) (ε.comp q)
  letI := hεq.choose
  letI := hεq.choose_spec
  have hεpπ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) (ε.comp (p.comp π))
  letI := hεpπ.choose
  letI := hεpπ.choose_spec
  have hεpπ' := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) ((ε.comp p).comp π)
  letI := hεpπ'.choose
  letI := hεpπ'.choose_spec
  have haεmπ := ringedToposTotalLeftPullback_coherence.{w}.2.1 (R := R) (S := B) ((a.comp εm).comp π)
  letI := haεmπ.choose
  letI := haεmπ.choose_spec
  -- Ringed whiskerings from `modulePullback_coherence`.
  obtain ⟨wσ, hwσ_alpha, -⟩ :=
    (modulePullback_coherence.2.2.2.2 ε ε q (p.comp π)).2 σ
  obtain ⟨we, hwe_alpha, -⟩ :=
    (modulePullback_coherence.2.2.2.2 (ε.comp p) (a.comp εm) π π).1 e
  set assocInv := ringedToposIsoSymm (RingedToposMorphism.associator ε p π) with hAssocInvDef
  set c : RingedToposMorphism.Iso (ε.comp q) ((a.comp εm).comp π) :=
    wσ.trans (assocInv.trans we) with hcDef
  have hassoc_alpha :
      (RingedToposMorphism.associator ε p π).toGeometricIso.alpha =
        Functor.associator ε.geometric.L p.geometric.L π.geometric.L := rfl
  refine ⟨c, ?_, ?_⟩
  · simp only [hcDef, RingedToposMorphism.Iso.trans_alpha, hwσ_alpha, hwe_alpha,
      hAssocInvDef, ringedToposIsoSymm_alpha, hassoc_alpha, Iso.trans_assoc]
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
    -- Expansions of the pasted pullback comparisons.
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
    have hPfac : ringedToposPastedPullbackComp p π q σ =
        (totalPullbackCompositionComparison.{w} p π).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} σ).symm := by
      have hinv := ringedToposPastedPullbackComp_inv p π q σ
      have hsymm : (ringedToposPastedPullbackComp p π q σ).symm =
          totalPullbackTwoMorphismComparison.{w} σ ≪≫
            totalPullbackCompositionComparison.{w} p π := by
        apply Iso.ext
        simp only [Iso.symm_hom, Iso.trans_hom]
        exact hinv
      have h2 := congrArg Iso.symm hsymm
      simpa only [Iso.symm_symm_eq, Iso.trans_symm] using h2
    -- Expansions of the derived pullback square isomorphisms.
    have hSc : ringedToposDerivedPullbackSquareIso ε π (a.comp εm) q c =
        (totalPullbackCompositionComparison.{w} (a.comp εm) π).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} c).symm ≪≫
          totalPullbackCompositionComparison.{w} ε q := by
      simp only [ringedToposDerivedPullbackSquareIso]
    have hSe : ringedToposDerivedPullbackSquareIso ε εm a p e =
        (totalPullbackCompositionComparison.{w} a εm).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} e).symm ≪≫
          totalPullbackCompositionComparison.{w} ε p := by
      simp only [ringedToposDerivedPullbackSquareIso]
    -- The comparison of the inverse associator.
    have hTassocInv : totalPullbackTwoMorphismComparison.{w} assocInv =
        (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator ε p π)).symm := by
      have hreflα : (RingedToposMorphism.Iso.refl ((ε.comp p).comp π)).toGeometricIso.alpha =
          Iso.refl ((ε.comp p).comp π).geometric.L := rfl
      have hAssocTrans : (RingedToposMorphism.associator ε p π).trans assocInv =
          RingedToposMorphism.Iso.refl ((ε.comp p).comp π) := by
        apply RingedToposMorphism.Iso.eq_of_alpha_eq
        simp only [RingedToposMorphism.Iso.trans_alpha, hAssocInvDef,
          ringedToposIsoSymm_alpha, hassoc_alpha, hreflα, Iso.self_symm_id]
      have h := totalPullbackTwoMorphismComparison_trans.{w}
        (RingedToposMorphism.associator ε p π) assocInv
      rw [hAssocTrans, hTrefl] at h
      have h2 := congrArg
        (fun i => (totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator ε p π)).symm ≪≫ i) h
      simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans, Iso.trans_refl] using h2.symm
    have hTc : totalPullbackTwoMorphismComparison.{w} c =
        totalPullbackTwoMorphismComparison.{w} wσ ≪≫
          totalPullbackTwoMorphismComparison.{w} assocInv ≪≫
          totalPullbackTwoMorphismComparison.{w} we := by
      rw [hcDef, totalPullbackTwoMorphismComparison_trans.{w},
        totalPullbackTwoMorphismComparison_trans.{w}]
    -- Associativity of the composition comparisons, from coherence.
    have hAssocC : totalPullbackTwoMorphismComparison.{w}
          (RingedToposMorphism.associator ε p π) ≪≫
          totalPullbackCompositionComparison.{w} ε (p.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π) =
        totalPullbackCompositionComparison.{w} (ε.comp p) π ≪≫
          Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} ε p)
            (ringedToposTotalLeftPullback M B π) ≪≫
          Functor.associator (ringedToposTotalLeftPullback R A ε)
            (ringedToposTotalLeftPullback A M p) (ringedToposTotalLeftPullback M B π) := by
      have hspecAssoc := (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec).2.2.2.1 ε p π
      have htwoAssoc : (ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose)
            (RingedToposMorphism.associator ε p π) =
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) := by
        rw [totalPullbackTwoMorphismComparison_eq.{w}]
        exact (totalPullbackTwoMorphismComparison_existsUnique.{w} _).choose_spec.2 _
          ((ringedToposTotalLeftPullback_coherence.{w}.2.2.choose_spec.choose_spec.choose_spec).2.2.1 _)
      rw [htwoAssoc] at hspecAssoc
      exact hspecAssoc
    -- Naturality in the two arguments.
    have hNatL : totalPullbackTwoMorphismComparison.{w} we ≪≫
          totalPullbackCompositionComparison.{w} (a.comp εm) π =
        totalPullbackCompositionComparison.{w} (ε.comp p) π ≪≫
          Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} e)
            (ringedToposTotalLeftPullback M B π) :=
      totalPullbackCompositionComparison_left_naturality π e we hwe_alpha
    have hNatR : totalPullbackTwoMorphismComparison.{w} wσ ≪≫
          totalPullbackCompositionComparison.{w} ε (p.comp π) =
        totalPullbackCompositionComparison.{w} ε q ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ) :=
      totalPullbackCompositionComparison_right_naturality ε σ wσ hwσ_alpha
    have hStepA : (totalPullbackCompositionComparison.{w} (a.comp εm) π).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm =
        (Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} e)
          (ringedToposTotalLeftPullback M B π)).symm ≪≫
          (totalPullbackCompositionComparison.{w} (ε.comp p) π).symm := by
      have h := congrArg Iso.symm hNatL
      simpa only [Iso.trans_symm] using h
    have hStepB : (totalPullbackCompositionComparison.{w} (ε.comp p) π).symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) ≪≫
          totalPullbackCompositionComparison.{w} ε (p.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π) =
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} ε p)
            (ringedToposTotalLeftPullback M B π) ≪≫
          Functor.associator (ringedToposTotalLeftPullback R A ε)
            (ringedToposTotalLeftPullback A M p) (ringedToposTotalLeftPullback M B π) := by
      have h := congrArg (fun i => (totalPullbackCompositionComparison.{w} (ε.comp p) π).symm ≪≫ i)
        hAssocC
      simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using h
    have hStepC : totalPullbackCompositionComparison.{w} ε (p.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ).symm =
        (totalPullbackTwoMorphismComparison.{w} wσ).symm ≪≫
          totalPullbackCompositionComparison.{w} ε q := by
      have h1 := congrArg (fun i => (totalPullbackTwoMorphismComparison.{w} wσ).symm ≪≫ i) hNatR
      have h2 : totalPullbackCompositionComparison.{w} ε (p.comp π) =
          (totalPullbackTwoMorphismComparison.{w} wσ).symm ≪≫
            totalPullbackCompositionComparison.{w} ε q ≪≫
            Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
              (totalPullbackTwoMorphismComparison.{w} σ) := by
        simpa only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans] using h1
      have h3 := congrArg (fun i => i ≪≫
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
          (totalPullbackTwoMorphismComparison.{w} σ).symm) h2
      simpa only [Iso.trans_assoc, ← Functor.isoWhiskerLeft_symm, Iso.self_symm_id,
        Iso.trans_refl] using h3
    -- Ternary forms of the first two steps.
    have hEqA : (totalPullbackCompositionComparison.{w} (a.comp εm) π).symm ≪≫
          (totalPullbackTwoMorphismComparison.{w} we).symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) ≪≫
          (totalPullbackTwoMorphismComparison.{w} wσ).symm ≪≫
          totalPullbackCompositionComparison.{w} ε q =
        (Functor.isoWhiskerRight (totalPullbackTwoMorphismComparison.{w} e)
          (ringedToposTotalLeftPullback M B π)).symm ≪≫
          (totalPullbackCompositionComparison.{w} (ε.comp p) π).symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) ≪≫
          (totalPullbackTwoMorphismComparison.{w} wσ).symm ≪≫
          totalPullbackCompositionComparison.{w} ε q := by
      have h := congrArg (fun i => i ≪≫
        (totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) ≪≫
          (totalPullbackTwoMorphismComparison.{w} wσ).symm ≪≫
          totalPullbackCompositionComparison.{w} ε q)) hStepA
      simpa only [Iso.trans_assoc] using h
    have hEqB : (totalPullbackCompositionComparison.{w} (ε.comp p) π).symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) ≪≫
          totalPullbackCompositionComparison.{w} ε (p.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π) ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π)).symm ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ)).symm =
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} ε p)
            (ringedToposTotalLeftPullback M B π) ≪≫
          Functor.associator (ringedToposTotalLeftPullback R A ε)
            (ringedToposTotalLeftPullback A M p) (ringedToposTotalLeftPullback M B π) ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π)).symm ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ)).symm := by
      have h := congrArg (fun i => i ≪≫
        ((Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π)).symm ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ)).symm)) hStepB
      simpa only [Iso.trans_assoc] using h
    have hEqB2 : (totalPullbackCompositionComparison.{w} (ε.comp p) π).symm ≪≫
          totalPullbackTwoMorphismComparison.{w} (RingedToposMorphism.associator ε p π) ≪≫
          totalPullbackCompositionComparison.{w} ε (p.comp π) ≪≫
          Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ).symm =
        Functor.isoWhiskerRight (totalPullbackCompositionComparison.{w} ε p)
            (ringedToposTotalLeftPullback M B π) ≪≫
          Functor.associator (ringedToposTotalLeftPullback R A ε)
            (ringedToposTotalLeftPullback A M p) (ringedToposTotalLeftPullback M B π) ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackCompositionComparison.{w} p π)).symm ≪≫
          (Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
            (totalPullbackTwoMorphismComparison.{w} σ)).symm := by
      simpa only [← Functor.isoWhiskerLeft_symm, Iso.self_symm_id_assoc] using hEqB
    -- Assemble.
    show ringedToposDerivedPullbackSquareIso ε π (a.comp εm) q c =
      Functor.isoWhiskerRight
          (ringedToposPastedPullbackComp a εm (a.comp εm)
            (RingedToposMorphism.Iso.refl (a.comp εm))).symm
          (ringedToposTotalLeftPullback M B π) ≪≫
        Functor.isoWhiskerRight (ringedToposDerivedPullbackSquareIso ε εm a p e)
          (ringedToposTotalLeftPullback M B π) ≪≫
        Functor.associator (ringedToposTotalLeftPullback R A ε)
          (ringedToposTotalLeftPullback A M p) (ringedToposTotalLeftPullback M B π) ≪≫
        Functor.isoWhiskerLeft (ringedToposTotalLeftPullback R A ε)
          (ringedToposPastedPullbackComp p π q σ)
    rw [hSc, hPmid, hSe, hPfac, hTc, hTassocInv]
    rw [show totalPullbackTwoMorphismComparison.{w}
        (RingedToposMorphism.Iso.refl (a.comp εm)) =
      Iso.refl (ringedToposTotalLeftPullback R M (a.comp εm)) from hTrefl (a.comp εm)]
    simp only [Iso.symm_symm_eq, Iso.trans_symm, Functor.isoWhiskerRight_trans,
      Functor.isoWhiskerLeft_trans, Functor.isoWhiskerRight_refl, Functor.isoWhiskerLeft_refl,
      ← Functor.isoWhiskerRight_symm, ← Functor.isoWhiskerLeft_symm, Iso.trans_assoc,
      Iso.self_symm_id_assoc, Iso.refl_trans]
    rw [hEqA, ← hStepC, hEqB2]

end HodgeAtoms.Stack
