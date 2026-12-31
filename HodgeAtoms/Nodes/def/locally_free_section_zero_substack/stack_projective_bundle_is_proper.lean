module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_factorization.atlas_representation_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_factorization.atlas_representation_map_lft
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For any scheme `B`, separated finite-type Deligne–Mumford stack `Y` over `B`, natural number
`r`, and finite locally free `𝒪_Y`-module `F` of constant rank `r`, the projective bundle
projection `p : P_Y(F) → Y` is proper. -/
@[blueprint "stack_projective_bundle_is_proper"]
theorem stackProjectiveBundle_isProper
    {B : AlgebraicGeometry.Scheme.{u}} {Y : StackOver B}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    IsProperMorphismDMStacks
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F hF,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F hF,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F hF⟩
      hY
      (stackProjectiveBundleProj Y hY.1 F hF) := by
  refine ⟨?qc, ?lft, ?diag, ?closed⟩
  case qc =>
    intro T t V hVopen hVcompact
    obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hY.1 F hF t
    let M := (projectiveBundleTestModule hY.1 F hF t).dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    have hfree : D.IsLocallyFree := M.property.1
    have : D.IsQuasicoherent := by
      have : D.IsLocallyFree := hfree
      infer_instance
    have : M.obj.IsQuasicoherent := this
    have hft :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        M
    have hProper : IsProper M.obj.projectiveBundleπ := by
      have := hft
      exact M.obj.isProper_projectiveBundleπ
    have hg : e.symm.hom ≫ R.toBase = yoneda.map M.obj.projectiveBundleπ := by
      rw [Iso.symm_hom, he, Iso.inv_hom_id_assoc]
    obtain ⟨ψ, eT, hfac⟩ :=
      spaceRep_fibFactor (stackProjectiveBundleProj Y hY.1 F hF).left T t R
        M.obj.projectiveBundle e.symm M.obj.projectiveBundleπ hg
    have hmap :
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack (stackProjectiveBundleProj Y hY.1 F hF).left t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (stackProjectiveBundleProj Y hY.1 F hF).left t)) :
          StackPoints (twoFibreProductStack (stackProjectiveBundleProj Y hY.1 F hF).left t) →
            StackPoints (schemeStack T)) =
        (eT ∘ M.obj.projectiveBundleπ ∘ ψ.symm) := hfac
    change IsCompact ((Classical.choose (points_map_continuous
      (X := twoFibreProductStack (stackProjectiveBundleProj Y hY.1 F hF).left t)
      (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (stackProjectiveBundleProj Y hY.1 F hF).left t)) :
        StackPoints (twoFibreProductStack (stackProjectiveBundleProj Y hY.1 F hF).left t) →
          StackPoints (schemeStack T)) ⁻¹' V)
    rw [hmap]
    have hV' : IsCompact (eT ⁻¹' V) := eT.isCompact_preimage.mpr hVcompact
    have hV'open : IsOpen (eT ⁻¹' V) := hVopen.preimage eT.continuous
    have hπcomp : IsCompact (M.obj.projectiveBundleπ ⁻¹' (eT ⁻¹' V)) :=
      QuasiCompact.isCompact_preimage (f := M.obj.projectiveBundleπ) (eT ⁻¹' V) hV'open hV'
    have hpre : (⇑eT ∘ ⇑M.obj.projectiveBundleπ ∘ ⇑ψ.symm) ⁻¹' V =
        ψ '' (M.obj.projectiveBundleπ ⁻¹' (eT ⁻¹' V)) := by
      ext z
      constructor
      · intro hz
        exact ⟨ψ.symm z, hz, ψ.apply_symm_apply z⟩
      · rintro ⟨x, hx, rfl⟩
        change eT (M.obj.projectiveBundleπ (ψ.symm (ψ x))) ∈ V
        rw [ψ.symm_apply_apply]
        exact hx
    rw [hpre]
    exact hπcomp.image ψ.continuous
  case lft =>
    intro T t A
    obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hY.1 F hF t
    let M := (projectiveBundleTestModule hY.1 F hF t).dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    have hfree : D.IsLocallyFree := M.property.1
    have : D.IsQuasicoherent := by
      have : D.IsLocallyFree := hfree
      infer_instance
    have : M.obj.IsQuasicoherent := this
    have hft :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        M
    have hProper : IsProper M.obj.projectiveBundleπ := by
      have := hft
      exact M.obj.isProper_projectiveBundleπ
    have hg : e.symm.hom ≫ R.toBase = yoneda.map M.obj.projectiveBundleπ := by
      rw [Iso.symm_hom, he, Iso.inv_hom_id_assoc]
    let p := (stackProjectiveBundleProj Y hY.1 F hF)
    have hfg := exists_atlas_map_to_representation p T t A R e.symm
    have hf := atlas_map_to_representation_locallyOfFiniteType p.left T t A R e.symm
    have hπ : LocallyOfFiniteType M.obj.projectiveBundleπ := inferInstance
    have hpre : yoneda.preimage (e.symm.hom ≫ R.toBase) = M.obj.projectiveBundleπ := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage, hg]
    rw [← hfg, hpre]
    exact MorphismProperty.comp_mem _ _ _ hf hπ
  case diag =>
    have hPproper : IsProperStack (stackProjectiveBundleProj Y hY.1 F hF).left := by
      refine ⟨(stackProjectiveBundleStack Y hY.1 F hF).X.isGroupoid, Y.X.isGroupoid, ?_⟩
      intro T t
      obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hY.1 F hF t
      let M := (projectiveBundleTestModule hY.1 F hF t).dual
      let D : SheafOfModules T.ringCatSheaf := M.obj
      have hfree : D.IsLocallyFree := M.property.1
      have : D.IsQuasicoherent := by
        have : D.IsLocallyFree := hfree
        infer_instance
      have : M.obj.IsQuasicoherent := this
      have hft :=
        FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
          M
      have hProper : IsProper M.obj.projectiveBundleπ := by
        have := hft
        exact M.obj.isProper_projectiveBundleπ
      refine ⟨R, ?_⟩
      rw [isProperHom_iff_of_iso e he.symm]
      exact ((scheme_agreement M.obj.projectiveBundleπ).2.2.2.2.2.2.2.2).2 hProper
    exact representableProperDM_morphism_relativeDiagonal
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F hF,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F hF,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F hF⟩ hY _ hPproper
  case closed =>
    intro T t
    obtain ⟨R, e, he⟩ := stackProjectiveBundle_chart Y hY.1 F hF t
    let M := (projectiveBundleTestModule hY.1 F hF t).dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    have hfree : D.IsLocallyFree := M.property.1
    have : D.IsQuasicoherent := by
      have : D.IsLocallyFree := hfree
      infer_instance
    have : M.obj.IsQuasicoherent := this
    have hft :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        M
    have hProper : IsProper M.obj.projectiveBundleπ := by
      have := hft
      exact M.obj.isProper_projectiveBundleπ
    have hg : e.symm.hom ≫ R.toBase = yoneda.map M.obj.projectiveBundleπ := by
      rw [Iso.symm_hom, he, Iso.inv_hom_id_assoc]
    obtain ⟨ψ, eT, hfac⟩ :=
      spaceRep_fibFactor (stackProjectiveBundleProj Y hY.1 F hF).left T t R
        M.obj.projectiveBundle e.symm M.obj.projectiveBundleπ hg
    change IsClosedMap (Classical.choose (points_map_continuous
      (X := twoFibreProductStack (stackProjectiveBundleProj Y hY.1 F hF).left t)
      (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (stackProjectiveBundleProj Y hY.1 F hF).left t)) :
      StackPoints (twoFibreProductStack (stackProjectiveBundleProj Y hY.1 F hF).left t) →
        StackPoints (schemeStack T))
    rw [hfac]
    exact eT.isClosedMap.comp
      ((Scheme.Hom.isClosedMap M.obj.projectiveBundleπ).comp ψ.symm.isClosedMap)

end HodgeAtoms.Stack
