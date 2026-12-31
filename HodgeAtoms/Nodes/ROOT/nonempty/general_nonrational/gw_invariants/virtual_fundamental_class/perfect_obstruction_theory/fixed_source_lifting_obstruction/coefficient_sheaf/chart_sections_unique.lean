module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

open Opposite MonoidalClosed

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- Uniqueness of the chart identification: two additive identifications satisfying the
evaluation formula agree. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientSheaf_chartSections_unique"]
theorem coefficientSheaf_chartSections_unique (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let F := coefficientSheaf q b J hJ X bX π hπ f hf
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    let O : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        CommRingCat.{u + 1} :=
      ⟨_, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    ∀ (identify₁ identify₂ : F.val.obj (op U) ≃+
        ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J)),
      (∀ (s : F.val.obj (op U)) {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
          (hJ' : v ≫ πU = schemeChartToBase V πStrong),
          let homOnV :=
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map (identify₁ s) ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J
          ∀ x : M.val.obj (op V),
            ((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
              (op (Over.mk r)) x).down = homOnV.app ⊤ x.down) →
      (∀ (s : F.val.obj (op U)) {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
          (hJ' : v ≫ πU = schemeChartToBase V πStrong),
          let homOnV :=
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map (identify₂ s) ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J
          ∀ x : M.val.obj (op V),
            ((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
              (op (Over.mk r)) x).down = homOnV.app ⊤ x.down) →
      identify₁ = identify₂ := by
  intro Ω fStrong πStrong F fU πU O M N identify₁ identify₂ h₁ h₂
  apply AddEquiv.ext
  intro s
  set t : F.val.obj (op U) := identify₂.symm (identify₁ s) with ht
  have hid : identify₂ t = identify₁ s := by
    rw [ht]
    exact AddEquiv.apply_symm_apply _ _
  have hst : s = t := by
    apply (SheafOfModules.ihomObjEquiv (R := O) M N U).injective
    ext W x
    obtain ⟨W'⟩ := W
    obtain ⟨V, _, r⟩ := W'
    obtain ⟨hΩ₁, hJ₁, hev₁⟩ := h₁ s r
    obtain ⟨hΩ₂, hJ₂, hev₂⟩ := h₂ t r
    have e₁ := hev₁ x
    have e₂ := hev₂ x
    refine ULift.ext ((e₁.trans ?_).trans e₂.symm)
    rw [hid]
  exact hid.symm.trans (congrArg (⇑identify₂) hst.symm)

end HodgeAtoms.Stack
