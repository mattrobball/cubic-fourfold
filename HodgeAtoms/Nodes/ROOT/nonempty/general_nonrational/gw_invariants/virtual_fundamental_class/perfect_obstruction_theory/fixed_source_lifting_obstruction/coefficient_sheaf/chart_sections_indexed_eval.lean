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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_pointwise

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

/-- The indexed matching condition for a morphism of restricted sheaves
implies the chart evaluation formula for that morphism and a homomorphism
between the pulled-back modules. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_indexed_evaluation_of_indexed"]
theorem coefficientChartSection_indexed_evaluation_of_indexed (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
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
    ∀ (m : M.over U ⟶ N.over U)
      (φ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J)),
      (∀ (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map φ).app ⊤ y =
          G W ((m.val.app (op W) (ULift.up ((E W).symm y))).down)) →
      (∀ {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
          (hJ' : v ≫ πU = schemeChartToBase V πStrong),
          let homOnV :=
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map φ ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J
          ∀ x : M.val.obj (op V),
            ((m.val.app (op (Over.mk r)) x).down = homOnV.app ⊤ x.down)) := by
  intro Ω fStrong πStrong M N fU πU D E G m φ
  have hΩW : ∀ Wt : Over U, (D Wt).hom ≫ fU = schemeChartToBase Wt.left fStrong :=
    fun Wt => chartRealizationRestrictionBaseCompatibility _ Y (op U) (op Wt.left)
      Wt.hom.op fStrong
  have hJW : ∀ Wt : Over U, (D Wt).hom ≫ πU = schemeChartToBase Wt.left πStrong :=
    fun Wt => chartRealizationRestrictionBaseCompatibility _ T (op U) (op Wt.left)
      Wt.hom.op πStrong
  intro hR V r
  refine ⟨hΩW (Over.mk r), hJW (Over.mk r), ?_⟩
  intro homOnV x
  have hspec := hR (Over.mk r) (E (Over.mk r) x.down)
  have hcan : (E (Over.mk r)).symm (E (Over.mk r) x.down) = x.down :=
    LinearEquiv.symm_apply_apply _ _
  rw [hcan] at hspec
  have hup : ULift.up x.down = x := ULift.up_down x
  rw [hup] at hspec
  exact (coefficientChartSection_indexed_pointwise q J X π f U
    (Over.mk r) φ x.down ((m.val.app (op (Over.mk r)) x).down)).mpr hspec

/-- The chart evaluation formula for a morphism of restricted sheaves and a
homomorphism between the pulled-back modules implies the indexed matching
condition for that morphism and homomorphism. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_indexed_of_evaluation"]
theorem coefficientChartSection_indexed_of_evaluation (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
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
    ∀ (m : M.over U ⟶ N.over U)
      (φ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J)),
      (∀ {V : Charts X} (r : V ⟶ U),
        let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ U.chart.hom)
        ∃ (hΩ : v ≫ fU = schemeChartToBase V fStrong)
          (hJ' : v ≫ πU = schemeChartToBase V πStrong),
          let homOnV :=
            (Scheme.Modules.pullbackCongr hΩ).inv.app Ω ≫
              (Scheme.Modules.pullbackComp v fU).inv.app Ω ≫
              (Scheme.Modules.pullback v).map φ ≫
              (Scheme.Modules.pullbackComp v πU).hom.app J ≫
              (Scheme.Modules.pullbackCongr hJ').hom.app J
          ∀ x : M.val.obj (op V),
            ((m.val.app (op (Over.mk r)) x).down = homOnV.app ⊤ x.down)) →
      (∀ (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map φ).app ⊤ y =
          G W ((m.val.app (op W) (ULift.up ((E W).symm y))).down)) := by
  intro Ω fStrong πStrong M N fU πU D E G m φ hEval W y
  obtain ⟨hΩ, hJ', hev⟩ := hEval W.hom
  have hev' := hev (ULift.up ((E W).symm y))
  simp only [ULift.up_down] at hev'
  have hpoint := (coefficientChartSection_indexed_pointwise q J X π f U
    W φ ((E W).symm y)
    ((m.val.app (op W) (ULift.up ((E W).symm y))).down)).mp hev'
  rw [LinearEquiv.apply_symm_apply] at hpoint
  exact hpoint

/-- Indexed addition: sums of homomorphisms matching restricted morphisms
add under the indexed matching condition. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_indexed_add"]
theorem coefficientChartSection_indexed_add (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N := quasiCoherentPullback X T π J hJ
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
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
    ∀ (mm₁ mm₂ mm : M.over U ⟶ N.over U)
      (φ₁ φ₂ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J)),
      (∀ (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map φ₁).app ⊤ y =
          G W ((mm₁.val.app (op W) (ULift.up ((E W).symm y))).down)) →
      (∀ (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map φ₂).app ⊤ y =
          G W ((mm₂.val.app (op W) (ULift.up ((E W).symm y))).down)) →
      (∀ (W : Over U) (x : M.val.obj (op W.left)),
        ((mm₁.val.app (op W) x).down + (mm₂.val.app (op W) x).down) =
          (mm.val.app (op W) x).down) →
      ∀ (W : Over U)
        (y : Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
        ((Scheme.Modules.pullback (D W).hom).map (φ₁ + φ₂)).app ⊤ y =
          G W ((mm.val.app (op W) (ULift.up ((E W).symm y))).down) := by
  intro Ω fStrong πStrong M N fU πU D E G mm₁ mm₂ mm φ₁ φ₂ h₁ h₂ hdown W y
  rw [CategoryTheory.Functor.map_add, Scheme.Modules.Hom.add_app,
    AddCommGrpCat.hom_add_apply, h₁ W y, h₂ W y]
  exact (map_add (G W) _ _).symm.trans (congrArg (G W) (hdown W _))

end HodgeAtoms.Stack
