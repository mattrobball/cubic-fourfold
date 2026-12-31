module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_augmentation_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cech_square_augmentation_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.cell_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_atlas_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_eq_transport_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_cube_cell_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_cube_cell_cancel

public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open AlgebraicGeometry CategoryTheory Bicategory Opposite SimplicialSpaceEtaleSite
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SM" => HodgeAtoms.Stack.ofPresheafHom
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The two pastings of a square of atlas maps agree whenever their
augmentation comparisons agree after transport on the outer chart. -/
theorem atlasSquare_cube_alpha
    {X₁ S₁ X₂ S₂ : StackInGroupoids.{u}}
    (hX₁ : IsDeligneMumford X₁) (hS₁ : IsDeligneMumford S₁)
    (hX₂ : IsDeligneMumford X₂) (hS₂ : IsDeligneMumford S₂)
    {f₁ : X₁.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {f₂ : X₂.toSchPseudofunctor ⟶ S₂.toSchPseudofunctor}
    {g : X₂.toSchPseudofunctor ⟶ X₁.toSchPseudofunctor}
    {h : S₂.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
    {e : g ≫ f₁ ≅ f₂ ≫ h}
    (A : SmoothAtlas S₁.toSchPseudofunctor) (B : SmoothAtlas X₁.toSchPseudofunctor)
    (C : SmoothAtlas S₂.toSchPseudofunctor) (D : SmoothAtlas X₂.toSchPseudofunctor)
    {d₁ : _} {d₂ : _} {p : _} {q : _} {pL pR : _}
    (hpLR : pL = pR)
    (σL : RingedToposMorphism.Iso (Ringed pL) ((Ringed d₁).comp (Ringed p)))
    (σR : RingedToposMorphism.Iso (Ringed pR) ((Ringed q).comp (Ringed d₂)))
    (d_P : RingedToposMorphism.Iso ((Ringed d₁).comp (Ringed p)) ((Ringed q).comp (Ringed d₂)))
    (eX : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hX₁.isAlgebraicStack (𝟙 X₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₁) B hX₁).comp (Ringed p))
      ((inducedEtaleRingedToposMorphism g hX₁ hX₂).comp
        (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₂) D hX₂)))
    (eS : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₁) A hS₁).comp (Ringed q))
      ((inducedEtaleRingedToposMorphism h hS₁ hS₂).comp
        (relativeCotangentAugmentation hS₂.isAlgebraicStack (𝟙 S₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₂) C hS₂)))
    (δ₁ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₁) A hS₁).comp (Ringed d₁))
      ((inducedEtaleRingedToposMorphism f₁ hS₁ hX₁).comp
        (relativeCotangentAugmentation hX₁.isAlgebraicStack (𝟙 X₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₁) B hX₁)))
    (δ'₁ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism f₁ hS₁ hX₁).comp
        (relativeCotangentAugmentation hX₁.isAlgebraicStack (𝟙 X₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₁) B hX₁))
      ((relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₁) A hS₁).comp (Ringed d₁)))
    (δ₂ : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hS₂.isAlgebraicStack (𝟙 S₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₂) C hS₂).comp (Ringed d₂))
      ((inducedEtaleRingedToposMorphism f₂ hS₂ hX₂).comp
        (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₂) D hX₂)))
    (δ'₂ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism f₂ hS₂ hX₂).comp
        (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₂) D hX₂))
      ((relativeCotangentAugmentation hS₂.isAlgebraicStack (𝟙 S₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₂) C hS₂).comp (Ringed d₂)))
    (cmpL : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₁) A hS₁).comp (Ringed pL))
      ((inducedEtaleRingedToposMorphism (g ≫ f₁) hS₁ hX₂).comp
        (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₂) D hX₂)))
    (cmpR : RingedToposMorphism.Iso
      ((relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₁) A hS₁).comp (Ringed pR))
      ((inducedEtaleRingedToposMorphism (f₂ ≫ h) hS₁ hX₂).comp
        (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
          (stackIdentity_isRepresentable X₂) D hX₂)))
    (δ_R δ_L : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism f₁ hS₁ hX₁).comp
        ((inducedEtaleRingedToposMorphism g hX₁ hX₂).comp
          (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
            (stackIdentity_isRepresentable X₂) D hX₂)))
      (((inducedEtaleRingedToposMorphism h hS₁ hS₂).comp
          (relativeCotangentAugmentation hS₂.isAlgebraicStack (𝟙 S₂.toSchPseudofunctor)
            (stackIdentity_isRepresentable S₂) C hS₂)).comp (Ringed d₂)))
    (hα₁ : δ'₁.toGeometricIso.alpha = δ₁.toGeometricIso.alpha.symm)
    (hα₂ : δ'₂.toGeometricIso.alpha = δ₂.toGeometricIso.alpha.symm)
    (hR : RingedToposChartCellPastes δ_R
      ((ringedToposIsoSymm (etaleRingedToposCompositionIso f₁ g hS₁ hX₁ hX₂)).trans
        ((etaleRingedToposTwoCellIso hS₁ hX₂ e).trans
          (etaleRingedToposCompositionIso h f₂ hS₁ hS₂ hX₂)))
      δ'₂ (RingedToposMorphism.Iso.refl _) (RingedToposMorphism.Iso.refl _))
    (hL : RingedToposChartCellPastes δ_L δ'₁ d_P
      (ringedToposIsoSymm eX) (ringedToposIsoSymm eS))
    (hcmpL_paste : RingedToposChartCellPastes cmpL δ₁ eX σL
      (etaleRingedToposCompositionIso f₁ g hS₁ hX₁ hX₂))
    (hcmpR_paste : RingedToposChartCellPastes cmpR eS δ₂ σR
      (etaleRingedToposCompositionIso h f₂ hS₁ hS₂ hX₂))
    (hcmp_alpha :
      eqToIso (congrArg (fun p =>
        ((relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
          (stackIdentity_isRepresentable S₁) A hS₁).comp (Ringed p)).geometric.L) hpLR.symm) ≪≫
        cmpL.toGeometricIso.alpha ≪≫
        Functor.isoWhiskerRight (etaleRingedToposTwoCellIso hS₁ hX₂ e).toGeometricIso.alpha
          (relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
            (stackIdentity_isRepresentable X₂) D hX₂).geometric.L =
      cmpR.toGeometricIso.alpha)
    (hdPα : d_P.toGeometricIso.alpha =
      σL.toGeometricIso.alpha.symm ≪≫
        eqToIso (congrArg (fun p => (Ringed p).geometric.L) hpLR) ≪≫
        σR.toGeometricIso.alpha) :
    δ_R = δ_L := by
  let g₁ := inducedEtaleRingedToposMorphism f₁ hS₁ hX₁
  let g₂ := inducedEtaleRingedToposMorphism f₂ hS₂ hX₂
  let ηX := inducedEtaleRingedToposMorphism g hX₁ hX₂
  let ηS := inducedEtaleRingedToposMorphism h hS₁ hS₂
  let ε₁ := relativeCotangentAugmentation hX₁.isAlgebraicStack (𝟙 X₁.toSchPseudofunctor)
    (stackIdentity_isRepresentable X₁) B hX₁
  let ε'₁ := relativeCotangentAugmentation hS₁.isAlgebraicStack (𝟙 S₁.toSchPseudofunctor)
    (stackIdentity_isRepresentable S₁) A hS₁
  let ε₂ := relativeCotangentAugmentation hX₂.isAlgebraicStack (𝟙 X₂.toSchPseudofunctor)
    (stackIdentity_isRepresentable X₂) D hX₂
  let ε'₂ := relativeCotangentAugmentation hS₂.isAlgebraicStack (𝟙 S₂.toSchPseudofunctor)
    (stackIdentity_isRepresentable S₂) C hS₂
  let δ_top := (ringedToposIsoSymm (etaleRingedToposCompositionIso f₁ g hS₁ hX₁ hX₂)).trans
    ((etaleRingedToposTwoCellIso hS₁ hX₂ e).trans
      (etaleRingedToposCompositionIso h f₂ hS₁ hS₂ hX₂))
  apply RingedToposMorphism.Iso.eq_of_alpha_eq
  have hRα := (ringedToposChartCellPastes_iff _ _ _ _ _).mp hR
  have hLα := (ringedToposChartCellPastes_iff _ _ _ _ _).mp hL
  have hcmpLα := (ringedToposChartCellPastes_iff _ _ _ _ _).mp hcmpL_paste
  have hcmpRα := (ringedToposChartCellPastes_iff _ _ _ _ _).mp hcmpR_paste
  rw [hcmpLα, hcmpRα] at hcmp_alpha
  have hδtopα : δ_top.toGeometricIso.alpha =
      (etaleRingedToposCompositionIso f₁ g hS₁ hX₁ hX₂).toGeometricIso.alpha.symm ≪≫
        (etaleRingedToposTwoCellIso hS₁ hX₂ e).toGeometricIso.alpha ≪≫
        (etaleRingedToposCompositionIso h f₂ hS₁ hS₂ hX₂).toGeometricIso.alpha := by
    dsimp only [δ_top]
    rw [RingedToposMorphism.Iso.trans_alpha, RingedToposMorphism.Iso.trans_alpha,
      ringedToposIsoSymm_alpha]
  have hreflX : (RingedToposMorphism.Iso.refl (ηX.comp ε₂)).toGeometricIso.alpha = Iso.refl _ :=
    (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  have hreflS : (RingedToposMorphism.Iso.refl (ηS.comp ε'₂)).toGeometricIso.alpha = Iso.refl _ :=
    (RingedToposMorphism.geometricIsoFromInverseImage_projections _).1
  rw [hδtopα, hα₂, hreflX, hreflS] at hRα
  rw [hdPα, hα₁] at hLα
  simp only [ringedToposIsoSymm_alpha] at hLα
  calc δ_R.toGeometricIso.alpha = _ := hRα
    _ = _ := by
      apply Iso.ext
      apply NatTrans.ext
      funext F
      have hEqF : (eqToIso (congrArg (fun p => (ε'₁.comp (Ringed p)).geometric.L)
          hpLR.symm)).inv.app F =
          (eqToIso (congrArg (fun p => (Ringed p).geometric.L) hpLR)).hom.app
            (ε'₁.geometric.L.obj F) := by
        subst hpLR
        rfl
      exact dmCotangentPresentationCubeCell_cancel F hEqF hcmp_alpha
    _ = δ_L.toGeometricIso.alpha := hLα.symm








end HodgeAtoms.Stack.CotangentLocal
