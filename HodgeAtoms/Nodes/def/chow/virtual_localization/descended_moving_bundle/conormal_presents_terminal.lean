module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The point of the source chart with an arrow over the chart map is terminal
over the point of the target chart, which is smooth over the target stack. -/
theorem terminal_of_dmCartesianChart {F X : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    (hi : Stack.IsClosedImmersion i)
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc_cart : IsDmCartesianChart c) [AlgebraicGeometry.IsClosedImmersion c.schemeMap] :
    let chartT : StackInGroupoids.Hom (schemeStack c.target.U) X :=
      (ofPresheafHom c.target.chart.inv.hom).vcomp c.target.object.v
    let x := (CoGrothendieck.map c.source.object.v).obj
      (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U)
        (ofPresheafHom c.source.chart.inv.hom))
    ∀ xarr : (CoGrothendieck.map i).obj x ⟶ schemePointObject chartT,
      xarr.base = c.schemeMap →
      IsRepresentableWith (HoldsViaSome @Smooth) chartT ∧
        Nonempty (IsTerminal (CostructuredArrow.mk xarr)) := by
  intro chartT x xarr hxarrbase
  obtain ⟨u, carr, hclosed_u, hterm_u⟩ := exists_terminal_arrow_of_isClosedImmersion hi chartT
  have : AlgebraicGeometry.IsClosedImmersion (show u.base ⟶ c.target.U from carr.base) :=
    hclosed_u
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) chartT := by
    have ht : IsRepresentableWith (HoldsViaSome @Etale) chartT :=
      chartTargetToX_isRepresentableEtale (X := X) c.target
    refine ⟨ht.1, ht.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := ht.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨a₀, ha₀, -⟩ := (terminal_arrow_iff carr).1 hterm_u x xarr
  have ha₀base : a₀.base ≫ carr.base = c.schemeMap := by
    have h1 := congrArg (fun k => k.base) ha₀
    change a₀.base ≫ carr.base = xarr.base at h1
    rw [hxarrbase] at h1
    exact h1
  obtain ⟨gammaIso⟩ := nonempty_iso_of_arrow_schemePointObject (T := u.base) chartT
    ((i.app ⟨op u.base⟩).toFunctor.obj u.fiber) carr
  obtain ⟨g, hg⟩ := hc_cart.exists_schemeMap_factor carr.base u.fiber gammaIso
  have hg₁ : a₀.base ≫ g = 𝟙 x.base := by
    apply (cancel_mono c.schemeMap).1
    simp only [Category.assoc, hg, ha₀base, Category.id_comp]
  have hg₂ : g ≫ a₀.base = 𝟙 u.base := by
    apply (cancel_mono carr.base).1
    simp only [Category.assoc, ha₀base, hg]
    exact (Category.id_comp _).symm
  let ebase : u.base ≅ x.base := ⟨g, a₀.base, hg₂, hg₁⟩
  have : AlgebraicGeometry.IsClosedImmersion (show x.base ⟶ c.target.U from xarr.base) := by
    rw [hxarrbase]; infer_instance
  exact ⟨hsm, terminal_arrow_of_base_eq (ν := i) carr hterm_u xarr ebase
    (by change carr.base = g ≫ xarr.base; rw [hxarrbase, hg])⟩

end HodgeAtoms
