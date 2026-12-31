module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.graph

/-! # Unfolding of the graph of the canonical chart comparison -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

/-- The relation between sections of the two sheaves, unfolded. -/
@[blueprint "HodgeAtoms.isDmConormalRelated_iff"]
theorem isDmConormalRelated_iff (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : ((relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF)).val.obj
      (op T))
    (n : (etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)).val.obj (op T)) :
    IsDmConormalRelated c T y n ↔ IsDmConormalLocalPair c T y n.down := by
  rfl

/-- The graph of the canonical chart comparison, unfolded. -/
@[blueprint "HodgeAtoms.isDmConormalGraph_iff"]
theorem isDmConormalGraph_iff (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : ((relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF)).val.obj
      (op T))
    (n : (etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)).val.obj (op T)) :
    IsDmConormalGraph c T y n ↔
      ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
        ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
          IsDmConormalRelated c T'
            (((relativeChartRestriction c.source.object).obj
              (dmConormalModule i hX hF)).val.map g.op y)
            ((etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
              c.schemeMap.conormal.obj
              (conormalSheaf_isQuasicoherent c.schemeMap)).val.map g.op n) := by
  rfl

end HodgeAtoms
