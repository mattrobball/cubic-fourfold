module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cartesian_chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.cartesian_chart_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.section_pair_at_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts

/-!
# Cartesian charts of a base change which lie over Cartesian charts
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option autoImplicit false

/-- Let `i` and `i'` be closed immersions of Deligne–Mumford stacks and `f` a map between their targets.
Around every point of the source of a Cartesian chart of `i'` there is a Cartesian chart of `i'`, étale over
the given one and with affine target, whose target maps over `f` to the affine target of a Cartesian chart
of `i`. -/
theorem exists_dmCartesianChart_over {F X F' X' : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {i' : StackInGroupoids.Hom F' X'} (f : StackInGroupoids.Hom X' X)
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hF' : IsDeligneMumford F'} {hX' : IsDeligneMumford X'}
    (hi : Stack.IsClosedImmersion i) (hi' : Stack.IsClosedImmersion i')
    (c' : RelativeDifferentialChart (f := i') (hX := hF') (hY := hX')) (hc' : IsDmCartesianChart c')
    (x : c'.source.U) :
    ∃ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
      (_ : IsAffine c.target.U)
      (d : RelativeDifferentialChart (f := i') (hX := hF') (hY := hX')) (_ : IsDmCartesianChart d)
      (_ : IsAffine d.target.U)
      (_ : ((sectionPairFunctor f hX hX').obj c.target.object).obj.obj (op d.target.object))
      (r : d.target.object ⟶ c'.target.object) (t : d.source.object ⟶ c'.source.object)
      (y : d.source.U),
      dmEtaleChartMap t ≫ c'.schemeMap = d.schemeMap ≫ dmEtaleChartMap r ∧ dmEtaleChartMap t y = x := by
  obtain ⟨D, hD, r, δ, W, hW, m, hδ⟩ :=
    exists_affine_sectionPair_at_point f hX' hX c'.target (c'.schemeMap x)
  obtain ⟨c, rfl, hc⟩ := (isClosedImmersion_dmCartesianChart (hF := hF) (hX := hX) hi).1 W
  obtain ⟨d, rfl, hd⟩ := (isClosedImmersion_dmCartesianChart (hF := hF') (hX := hX') hi').1 D
  have hcl := (isClosedImmersion_dmCartesianChart (hF := hF') (hX := hX') hi').2 c' hc'
  have hmono : Mono c'.schemeMap := inferInstance
  obtain ⟨t, ht⟩ := hc'.exists_chart_lift d.source
    (((sectionPairFunctor i' hX' hF').map r).hom.app (op d.source.object) d.square)
  have ht' : dmEtaleChartMap t ≫ c'.schemeMap = d.schemeMap ≫ dmEtaleChartMap r :=
    ht.trans (relativeChartMap_map i' hF' hX' d.source r d.square)
  obtain ⟨y, hy⟩ := hd.exists_source_point r t ht' δ x hδ
  exact ⟨c, hc, hW, d, hd, hD, m, r, t, y, ht', hy⟩

end HodgeAtoms
