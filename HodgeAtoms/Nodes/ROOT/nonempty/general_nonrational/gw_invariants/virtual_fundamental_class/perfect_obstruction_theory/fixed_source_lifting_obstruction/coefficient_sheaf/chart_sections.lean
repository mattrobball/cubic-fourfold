module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_of_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_hom_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_reconstruction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_pointwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_indexed_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_indexed_hom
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

/-- The chart identification is characterized by evaluating the restricted homomorphism
on each chart over the given chart. -/
@[blueprint "fixed_source_coefficient_chart_sections"]
theorem coefficientSheaf_chartSections (U : Charts X) :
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
    ∃! identify : F.val.obj (op U) ≃+
        ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J),
      ∀ (s : F.val.obj (op U)) {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
          (hJ' : v ≫ πU = schemeChartToBase V πStrong),
          let homOnV :=
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map (identify s) ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J
          ∀ x : M.val.obj (op V),
            ((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
              (op (Over.mk r)) x).down = homOnV.app ⊤ x.down := by
  obtain ⟨φ, hinj, hsurj, hadd, hmatch⟩ :=
    coefficientChartSection_exists_function q b J hJ X bX π hπ f hf U
  let g := AddMonoidHom.mk' φ hadd
  have hg : Function.Bijective g := ⟨hinj, hsurj⟩
  let e := AddEquiv.ofBijective g hg
  have he (s : (coefficientSheaf q b J hJ X bX π hπ f hf).val.obj (op U)) : e s = φ s :=
    (AddEquiv.ofBijective_apply g hg s).trans (congrFun (AddMonoidHom.mk'_apply φ hadd) s)
  refine ⟨e, ?_, ?_⟩
  · intro s V r
    refine coefficientChartSection_indexed_evaluation_of_indexed q J hJ X π f U _ (e s) ?_ r
    rw [he s]
    exact hmatch s
  · intro e' he'
    apply coefficientSheaf_chartSections_unique q b J hJ X bX π hπ f hf U e' e he'
    intro s V r
    refine coefficientChartSection_indexed_evaluation_of_indexed q J hJ X π f U _ (e s) ?_ r
    rw [he s]
    exact hmatch s

/-- The unique additive chart identification for coefficient sections. -/
def coefficientChartEquiv (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let F := coefficientSheaf q b J hJ X bX π hπ f hf
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    F.val.obj (op U) ≃+
      ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J) :=
  (coefficientSheaf_chartSections q b J hJ X bX π hπ f hf U).exists.choose

/-- Evaluate the chart identification after restricting to another chart. -/
theorem coefficientChartEquiv_eval (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let F := coefficientSheaf q b J hJ X bX π hπ f hf
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    let OS : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        CommRingCat.{u + 1} :=
      ⟨_, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    let identify := coefficientChartEquiv q b J hJ X bX π hπ f hf U
    ∀ (s : F.val.obj (op U)) {V : Charts X} (r : V ⟶ U),
      let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
      ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
        (hJ' : v ≫ πU = schemeChartToBase V πStrong),
        let homOnV :=
          (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
            (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
            (Scheme.Modules.pullback v).map (identify s) ≫
            (Scheme.Modules.pullbackComp v πU).hom.app J ≫
            (Scheme.Modules.pullbackCongr hJ').hom.app J
        ∀ x : M.val.obj (op V),
          ((SheafOfModules.ihomObjEquiv (R := OS) M N U s).val.app
            (op (Over.mk r)) x).down = homOnV.app ⊤ x.down := by
  exact (coefficientSheaf_chartSections q b J hJ X bX π hπ f hf U).exists.choose_spec

end HodgeAtoms.Stack
