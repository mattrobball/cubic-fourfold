module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeCharts(" X ")" =>
  InducedCategory (AlgebraicSpaceEtaleObject X) (fun A : SchemeChartEtaleObjectData X => A.object)

set_option backward.isDefEq.respectTransparency false in
/-- The object and arrow maps of the scheme-chart inclusion into the
total category of the slice extension, evaluating each scheme chart at its identity section. -/
@[blueprint "scheme_chart_to_big_flat_prefunctor"]
def schemeChartToBigFlatPrefunctor
    (G : Pseudofunctor (LocallyDiscrete Schemeᵒᵖ) Cat.{u, u + 1}) :
    SchemeCharts(G) ⥤q Pseudofunctor.CoGrothendieck G :=
  let chartObject (A : SchemeCharts(G)) : Pseudofunctor.CoGrothendieck G :=
    ⟨A.U, (A.toX.app ⟨op A.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 A.U)))⟩
  let chartMap {A B : SchemeCharts(G)} (f : A ⟶ B) :
      chartObject A ⟶ chartObject B := by
    let k : A.U ⟶ B.U :=
      AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom)
    let x := A.chart.inv.hom.app (op A.U) (𝟙 A.U)
    let y := B.chart.inv.hom.app (op B.U) (𝟙 B.U)
    have hk : AlgSpace.ofScheme.map k = A.chart.inv ≫ f.hom.φ ≫ B.chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    have hchart : A.chart.inv ≫ f.hom.φ = AlgSpace.ofScheme.map k ≫ B.chart.inv := by
      rw [hk]
      simp
    have h : f.hom.φ.hom.app (op A.U) x = B.object.V.obj.map k.op y := by
      calc
        _ = B.chart.inv.hom.app (op A.U) ((yoneda.obj B.U).map k.op (𝟙 B.U)) := by
          simpa [x, AlgSpace.ofScheme_map_hom] using
            congrArg (fun l : AlgSpace.ofScheme.obj A.U ⟶ B.object.V =>
              l.hom.app (op A.U) (𝟙 A.U)) hchart
        _ = _ := NatTrans.naturality_apply B.chart.inv.hom k.op (𝟙 B.U)
    refine ⟨k, ?_⟩
    exact (f.hom.α (op A.U) x).hom ≫
      (B.object.v.app ⟨op A.U⟩).toFunctor.map
        (show ULift.up (Discrete.mk (f.hom.φ.hom.app (op A.U) x)) ⟶
            ULift.up (Discrete.mk (B.object.V.obj.map k.op y)) from ⟨h⟩) ≫
      (B.object.v.naturality k.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk y))
  { obj := chartObject, map := chartMap }

end HodgeAtoms.Stack
