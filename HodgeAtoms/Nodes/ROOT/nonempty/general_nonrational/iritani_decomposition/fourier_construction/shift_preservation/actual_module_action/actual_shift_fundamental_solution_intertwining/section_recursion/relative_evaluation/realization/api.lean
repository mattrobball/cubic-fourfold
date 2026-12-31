module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_comparison.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- The comparison respects a composite, including transport from an equal map. -/
theorem seidelRealizationComp {Y X F : Scheme.{0}} (i : F ⟶ X) (g : X ⟶ Y)
    (j : F ⟶ Y) (ca : j = i ≫ g) (Ω : Y.Modules)
    (ha : schemeStackMap j = (schemeStackMap i).vcomp (schemeStackMap g)) :
    let hY := schemeStack_isDeligneMumford Y
    let hF := schemeStack_isDeligneMumford F
    let C := dmModulePullback (schemeStackMap i) (schemeStack_isDeligneMumford X) hF
    let W := (normalChartEtaleModule Y).obj Ω
    (bigJFixed_pullback_comparison j).hom.app Ω ≫
      (dmModulePullbackCongr hY hF ha).hom.app W ≫
      (dmModulePullbackComp (schemeStackMap i) (schemeStackMap g) hF (schemeStack_isDeligneMumford X) hY).inv.app W =
    (normalChartEtaleModule F).map ((Scheme.Modules.pullbackCongr ca).hom.app Ω) ≫
      (normalChartEtaleModule F).map ((Scheme.Modules.pullbackComp i g).inv.app Ω) ≫
      (bigJFixed_pullback_comparison i).hom.app ((Scheme.Modules.pullback g).obj Ω) ≫
      C.map ((bigJFixed_pullback_comparison g).hom.app Ω) := by
  subst j
  dsimp only
  have hc := normalChartEtaleModulePullbackComparison_comp i g Ω
  have trim {A : Type 2} [Category.{1} A] {a b c d e : A}
      {u : a ⟶ e} {v : a ⟶ b} {w : b ⟶ c} {x : c ⟶ d} (z : e ≅ d)
      (h : u = v ≫ w ≫ x ≫ z.inv) : u ≫ z.hom = v ≫ w ≫ x := by
    rw [h, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hd := trim ((projectiveBundleInducedEtaleCompIso i g).app
      ((normalChartEtaleModule Y).obj Ω)) hc
  have coh : dmModulePullbackCongr (schemeStack_isDeligneMumford Y)
      (schemeStack_isDeligneMumford F) ha ≪≫
        (dmModulePullbackComp (schemeStackMap i) (schemeStackMap g)
          (schemeStack_isDeligneMumford F) (schemeStack_isDeligneMumford X)
          (schemeStack_isDeligneMumford Y)).symm =
        projectiveBundleInducedEtaleCompIso i g := by
    let hF := schemeStack_isDeligneMumford F
    let hX := schemeStack_isDeligneMumford X
    let hY := schemeStack_isDeligneMumford Y
    have h1 := dmModulePullbackComp_eq_etaleModuleCompIso (schemeStackMap i) (schemeStackMap g) hF hX hY
    have h2 := etaleModuleCompIso_eq (schemeStackMap g) (schemeStackMap i) hY hX hF
    have h3 := projectiveBundleInducedEtaleCompIso_def i g
    have h4 := dmModulePullbackCongr_def hY hF ha
    refine Eq.trans ?_ h3.symm
    refine congrArg₂ Iso.trans h4 ?_
    exact (congrArg Iso.symm h1).trans h2
  rw [← coh] at hd
  simp only [Iso.app_hom, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom] at hd
  have hp : (Scheme.Modules.pullbackCongr (rfl : i ≫ g = i ≫ g)).hom.app Ω = 𝟙 _ := by rfl
  have hb : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (M : B.Modules),
      (bigJFixed_pullback_comparison f).hom.app M =
        (normalChartEtaleModulePullbackComparison f).hom.app M := by
    intro A B f M
    change (normalChartEtaleModulePullbackComparison f).hom.app M ≫ 𝟙 _ = _
    rw [Category.comp_id]
  rw [hp, (normalChartEtaleModule F).map_id, Category.id_comp, hb, hb, hb]
  dsimp only [dmModulePullback, Functor.comp_obj] at hd ⊢
  with_reducible exact hd

end HodgeAtoms
