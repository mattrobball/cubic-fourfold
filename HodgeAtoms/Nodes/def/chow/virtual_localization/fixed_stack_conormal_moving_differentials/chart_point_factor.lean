module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stack_lift
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An object of the source stack over a point of the target chart gives
an actual scheme factorization through the Cartesian source chart. -/
theorem IsDmCartesianChart.exists_schemeMap_factor
    {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)}
    (hc : IsDmCartesianChart c) {T : Scheme.{u}} (a : T ⟶ c.target.U)
    (z : F.toSchPseudofunctor.obj ⟨op T⟩)
    (γ : (i.app ⟨op T⟩).toFunctor.obj z ≅
      (c.target.object.v.app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (c.target.chart.inv.hom.app (op T) a)))) :
    ∃ g : T ⟶ c.source.U, g ≫ c.schemeMap = a := by
  obtain ⟨sq, h1, h2, h3, _⟩ := hc.isTwoCartesianWithCell.exists_square
  have hcart : IsTwoCartesian (A := ofAlgSpace c.source.object.V)
      (C := ofAlgSpace c.target.object.V) c.source.object.v
      (ofPresheafHom c.square.1.hom) i c.target.object.v := ⟨sq, h1, h2, h3⟩
  obtain ⟨y, _, ⟨e⟩⟩ := Stack.exists_lift_of_isTwoCartesian hcart T z _ γ
  let b : c.source.object.V.obj.obj (op T) := y.down.as
  have hb : c.square.1.hom.app (op T) b = c.target.chart.inv.hom.app (op T) a :=
    Discrete.eq_of_hom e.hom
  let g : T ⟶ c.source.U := c.source.chart.hom.hom.app (op T) b
  have hg : c.source.chart.inv.hom.app (op T) g = b :=
    congrArg (fun k : c.source.object.V ⟶ c.source.object.V => k.hom.app (op T) b)
      c.source.chart.hom_inv_id
  have ha : c.target.chart.hom.hom.app (op T) (c.target.chart.inv.hom.app (op T) a) = a :=
    congrArg (fun k : AlgSpace.ofScheme.obj c.target.U ⟶ AlgSpace.ofScheme.obj c.target.U =>
      k.hom.app (op T) a) c.target.chart.inv_hom_id
  refine ⟨g, ?_⟩
  have hmap := relativeChartMap_yonedaMap i hF hX c.source c.target c.square
  have hval := congrArg (fun k : yoneda.obj c.source.U ⟶ yoneda.obj c.target.U =>
    k.app (op T) g) hmap
  exact hval.trans ((congrArg (c.target.chart.hom.hom.app (op T))
    ((congrArg (c.square.1.hom.app (op T)) hg).trans hb)).trans ha)

end HodgeAtoms
