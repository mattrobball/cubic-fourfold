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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_reconstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_indexed_eval

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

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

/-- Surjectivity form of the indexed matching condition: every homomorphism
between the pulled-back modules matches some coefficient section. -/
private theorem coefficientChartSection_indexed_of_hom (U : Charts X) :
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
    let D : Over U → Over U.U :=
      fun Wt => Over.mk (AlgSpace.ofScheme.preimage
        (Wt.left.chart.inv ≫ Wt.hom.hom.φ ≫ U.chart.hom))
    let E : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left fStrong)).obj Ω, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op Wt.left)
            Wt.hom.op fStrong)).app Ω).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv fU Ω (D Wt))
    let G : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left πStrong)).obj J, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback πU).obj J), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op Wt.left)
            Wt.hom.op πStrong)).app J).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv πU J (D Wt))
    ∀ (ψ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J)),
      ∃ s : F.val.obj (op U),
        ∀ (W : Over U)
          (y : Γ((Scheme.Modules.pullback (D W).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
          ((Scheme.Modules.pullback (D W).hom).map ψ).app ⊤ y =
            G W (((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
              (op W) (ULift.up ((E W).symm y))).down) := by
  intro Ω fStrong πStrong F fU πU O M N D E G ψ
  obtain ⟨s, hs⟩ := coefficientChartSection_of_hom q b J hJ X bX π hπ f hf U ψ
  refine ⟨s, ?_⟩
  exact coefficientChartSection_indexed_of_evaluation q J hJ X π f U
    ((SheafOfModules.ihomObjEquiv (R := O) M N U) s) ψ hs

/-- Injectivity from chart evaluation: a function from coefficient sections to
homomorphisms between the pulled-back modules that satisfies the chart
evaluation formula for every section is injective. -/
private theorem coefficientChartSection_injective_of_evaluation (U : Charts X) :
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
    ∀ (φ : F.val.obj (op U) →
        ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J)),
      (∀ (s : F.val.obj (op U)) {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
          (hJ' : v ≫ πU = schemeChartToBase V πStrong),
          let homOnV :=
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map (φ s) ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J
          ∀ x : M.val.obj (op V),
            ((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
              (op (Over.mk r)) x).down = homOnV.app ⊤ x.down) →
      Function.Injective φ := by
  intro Ω fStrong πStrong F fU πU O M N φ evhyp s t hst
  apply (SheafOfModules.ihomObjEquiv (R := O) M N U).injective
  ext W x
  obtain ⟨W'⟩ := W
  obtain ⟨V, _, r⟩ := W'
  obtain ⟨hΩ₁, hJ₁, hev₁⟩ := evhyp s r
  obtain ⟨hΩ₂, hJ₂, hev₂⟩ := evhyp t r
  have e₁ := hev₁ x
  have e₂ := hev₂ x
  refine ULift.ext ((e₁.trans ?_).trans e₂.symm)
  rw [hst]

/-- Existence of the underlying additive bijection: a bijective additive function
from coefficient sections to homomorphisms between the pulled-back modules whose
values match the restricted morphisms in the indexed sense. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_exists_function"]
theorem coefficientChartSection_exists_function (U : Charts X) :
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
    let D : Over U → Over U.U :=
      fun Wt => Over.mk (AlgSpace.ofScheme.preimage
        (Wt.left.chart.inv ≫ Wt.hom.hom.φ ≫ U.chart.hom))
    let E : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left fStrong)).obj Ω, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op Wt.left)
            Wt.hom.op fStrong)).app Ω).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv fU Ω (D Wt))
    let G : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left πStrong)).obj J, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback πU).obj J), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op Wt.left)
            Wt.hom.op πStrong)).app J).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv πU J (D Wt))
    ∃ φ : F.val.obj (op U) →
        ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J),
      Function.Injective φ ∧ Function.Surjective φ ∧
      (∀ s t : F.val.obj (op U), φ (s + t) = φ s + φ t) ∧
      ∀ (s : F.val.obj (op U)) (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map (φ s)).app ⊤ y =
          G W (((SheafOfModules.ihomObjEquiv (R := O) M N U s).val.app
            (op W) (ULift.up ((E W).symm y))).down) := by
  intro Ω fStrong πStrong F fU πU O M N D E G
  let m := SheafOfModules.ihomObjEquiv (R := O) M N U
  have recAll := fun s : F.val.obj (op U) =>
    coefficientChartSection_indexed_reconstruction q J hJ X π f U (m s)
  choose φ hφ hu using recAll
  have ev := fun (s : F.val.obj (op U)) {V : Charts X} (r : V ⟶ U) =>
    coefficientChartSection_indexed_evaluation_of_indexed q J hJ X π f U (m s) (φ s) (hφ s) r
  have hinj : Function.Injective φ :=
    coefficientChartSection_injective_of_evaluation q b J hJ X bX π hπ f hf U φ ev
  have hsurj : Function.Surjective φ := by
    intro ψ
    obtain ⟨s, hs⟩ := coefficientChartSection_indexed_of_hom
      q b J hJ X bX π hπ f hf U ψ
    refine ⟨s, (hu s ψ ?_).symm⟩
    exact hs
  have hadd : ∀ s t : F.val.obj (op U), φ (s + t) = φ s + φ t := by
    intro s t
    refine (hu (s + t) (φ s + φ t) ?_).symm
    have hdown : ∀ (W : Over U) (x : M.val.obj (op W.left)),
        ((m s).val.app (op W) x).down + ((m t).val.app (op W) x).down =
          ((m (s + t)).val.app (op W) x).down := by
      intro W x
      have h := SheafOfModules.ihomObjEquiv_add_app (R := O) M N U s t W.hom x
      have h2 := congrArg ULift.down h
      exact h2.symm
    exact coefficientChartSection_indexed_add q J hJ X π f U (m s) (m t) (m (s + t))
      (φ s) (φ t) (hφ s) (hφ t) hdown
  exact ⟨φ, hinj, hsurj, hadd, hφ⟩

end HodgeAtoms.Stack
