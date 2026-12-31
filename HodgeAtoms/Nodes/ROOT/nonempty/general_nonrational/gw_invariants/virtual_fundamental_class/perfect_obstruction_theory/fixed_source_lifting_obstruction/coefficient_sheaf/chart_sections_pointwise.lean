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

/-- Pointwise change of coordinates: applying the five-factor chart
homomorphism built from a homomorphism between the pulled-back modules is
the same, after the coordinate equivalences, as applying its pullback
along the scheme chart map. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_indexed_pointwise"]
theorem coefficientChartSection_indexed_pointwise (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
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
    ∀ (W : Over U)
      (φ : ((Scheme.Modules.pullback fU).obj Ω ⟶ (Scheme.Modules.pullback πU).obj J))
      (x : Γ((Scheme.Modules.pullback (schemeChartToBase W.left fStrong)).obj Ω, ⊤))
      (z : Γ((Scheme.Modules.pullback (schemeChartToBase W.left πStrong)).obj J, ⊤)),
      z = (((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W.left)
            W.hom.op fStrong)).inv.app Ω ≫
        (Scheme.Modules.pullbackComp (D W).hom fU).inv.app Ω ≫
        (Scheme.Modules.pullback (D W).hom).map φ ≫
        (Scheme.Modules.pullbackComp (D W).hom πU).hom.app J ≫
        (Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op W.left)
            W.hom.op πStrong)).hom.app J).app ⊤) x ↔
      ((Scheme.Modules.pullback (D W).hom).map φ).app ⊤ (E W x) = G W z := by
  intro Ω fStrong πStrong fU πU D E G W φ x z
  have hE : ∀ (W' : Over U)
      (y : Γ((Scheme.Modules.pullback (schemeChartToBase W'.left fStrong)).obj Ω, ⊤)),
      E W' y = ((Scheme.Modules.pullbackComp (D W').hom fU).inv.app Ω).app ⊤
        ((((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W'.left)
            W'.hom.op fStrong)).app Ω).inv).app ⊤ y) := by
    intro W' y
    calc E W' y = (Scheme.Modules.bigSectionsPullbackEquiv fU Ω (D W'))
          ((AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
            ((Scheme.Modules.pullbackCongr
              (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W'.left)
                W'.hom.op fStrong)).app Ω).symm ⊤) y) := rfl
      _ = ((Scheme.Modules.pullbackComp (D W').hom fU).inv.app Ω).app ⊤
          ((AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
            ((Scheme.Modules.pullbackCongr
              (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W'.left)
                W'.hom.op fStrong)).app Ω).symm ⊤) y) :=
          Scheme.Modules.bigSectionsPullbackEquiv_apply fU Ω (D W') _
      _ = ((Scheme.Modules.pullbackComp (D W').hom fU).inv.app Ω).app ⊤
          ((((Scheme.Modules.pullbackCongr
            (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W'.left)
              W'.hom.op fStrong)).app Ω).inv).app ⊤ y) := by
          rw [Scheme.Modules.sectionsLinearEquiv_apply, Iso.symm_hom] <;> rfl
  have hFsymm : ∀ (W' : Over U)
      (z' : Γ((Scheme.Modules.pullback (D W').hom).obj
        ((Scheme.Modules.pullback πU).obj J), ⊤)),
      (G W').symm z' = ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op W'.left)
            W'.hom.op πStrong)).hom.app J).app ⊤
        (((Scheme.Modules.pullbackComp (D W').hom πU).hom.app J).app ⊤ z') := by
    intro W' z'
    have h1 : (G W').symm z' =
        (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
          ((Scheme.Modules.pullbackCongr
            (chartRealizationRestrictionBaseCompatibility _ T (op U) (op W'.left)
              W'.hom.op πStrong)).app J).symm ⊤).symm
          ((Scheme.Modules.bigSectionsPullbackEquiv πU J (D W')).symm z') := rfl
    rw [h1, Scheme.Modules.bigSectionsPullbackEquiv_symm_apply,
      Scheme.Modules.sectionsLinearEquiv_symm_apply, Iso.symm_inv] <;> rfl
  have hconv : ∀ (φm : ((Scheme.Modules.pullback fU).obj Ω ⟶
        (Scheme.Modules.pullback πU).obj J)) (W' : Over U)
      (y : Γ((Scheme.Modules.pullback (schemeChartToBase W'.left fStrong)).obj Ω, ⊤)),
      (G W').symm (((Scheme.Modules.pullback (D W').hom).map φm).app ⊤ (E W' y)) =
        ((((Scheme.Modules.pullbackCongr
            (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W'.left)
              W'.hom.op fStrong)).inv.app Ω ≫
          (Scheme.Modules.pullbackComp (D W').hom fU).inv.app Ω ≫
          (Scheme.Modules.pullback (D W').hom).map φm ≫
          (Scheme.Modules.pullbackComp (D W').hom πU).hom.app J ≫
          (Scheme.Modules.pullbackCongr
            (chartRealizationRestrictionBaseCompatibility _ T (op U) (op W'.left)
              W'.hom.op πStrong)).hom.app J).app ⊤) y) := by
    intro φm W' y
    rw [hFsymm, hE]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rfl
  rw [← hconv φ W x]
  exact eq_comm.trans (G W).symm_apply_eq

end HodgeAtoms.Stack
