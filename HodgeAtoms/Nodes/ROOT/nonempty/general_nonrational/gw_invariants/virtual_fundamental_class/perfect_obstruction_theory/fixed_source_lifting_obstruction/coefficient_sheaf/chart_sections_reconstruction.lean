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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_hom_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_linear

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

/-- Reconstruction of a homomorphism between the pulled-back modules from a
single morphism of restricted sheaves: the indexed family transported from
`coefficientChartSection_linear_naturality` comes from a unique homomorphism
matching every iterated chart section. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_indexed_reconstruction"]
theorem coefficientChartSection_indexed_reconstruction (U : Charts X) :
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
    ∀ (m : M.over U ⟶ N.over U),
      ∃! φ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J),
        ∀ (W : Over U)
          (y : Γ((Scheme.Modules.pullback (D W).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤)),
          ((Scheme.Modules.pullback (D W).hom).map φ).app ⊤ y =
            G W ((m.val.app (op W) (ULift.up ((E W).symm y))).down) := by
  intro Ω fStrong πStrong M N fU πU D E G m
  obtain ⟨l, hl, hn⟩ := coefficientChartSection_linear_naturality q J hJ X π f U m
  set Lof : ∀ W : Over U,
      Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback fU).obj Ω), ⊤)
        →ₗ[Γ((D W).left, ⊤)]
        Γ((Scheme.Modules.pullback (D W).hom).obj
          ((Scheme.Modules.pullback πU).obj J), ⊤) :=
    fun W => (G W).toLinearMap.comp ((l W).comp (E W).symm.toLinearMap) with hLdef
  have hD : ∀ W : Over U, Etale (D W).hom := by
    intro W
    have hdeq : (D W).hom = dmEtaleChartMap (Z := ofAlgSpace X) W.hom.hom := by
      show AlgSpace.ofScheme.preimage
        (W.left.chart.inv ≫ W.hom.hom.φ ≫ U.chart.hom) = _
      exact (dmEtaleChartMap_def W.hom.hom).symm
    rw [hdeq]
    exact coefficientChartOver_etale X U W
  have hpresent : ∀ (T : Over U.U), Etale T.hom → ∃ W : Over U, D W = T := by
    intro T hT
    obtain ⟨W, hW⟩ := coefficientChartOver_strictPresentation X U T hT
    refine ⟨W, ?_⟩
    rw [dmEtaleChartMap_def] at hW
    exact hW
  obtain ⟨φ, hφmatch, hφuniq⟩ := coefficientHom_of_indexedFamily D hD hpresent Lof
    (by intro W' W a y; exact hn a y)
  refine ⟨φ, ?_, ?_⟩
  · intro W y
    have h1 := hφmatch W y
    rw [Scheme.bigPresheafFunctor_map_app_apply] at h1
    refine h1.trans ?_
    show G W (l W ((E W).symm y)) =
      G W ((m.val.app (op W) (ULift.up ((E W).symm y))).down)
    exact congrArg (G W) (hl W ((E W).symm y))
  · intro ψ hψ
    apply hφuniq
    intro W t
    rw [Scheme.bigPresheafFunctor_map_app_apply, hψ W t]
    show G W ((m.val.app (op W) (ULift.up ((E W).symm t))).down) =
      G W (l W ((E W).symm t))
    exact (congrArg (G W) (hl W ((E W).symm t))).symm

end HodgeAtoms.Stack
