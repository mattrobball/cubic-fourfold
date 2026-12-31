module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization

/-!
# The graph of the canonical chart comparison of the conormal module
-/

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

/-- A section `y` of the restricted conormal module and a section `n` of the realization of the
conormal sheaf over an étale scheme of the source chart are related if they come from one section of
the ideal sheaf on a chart of the target. -/
@[blueprint "HodgeAtoms.IsDmConormalRelated"]
def IsDmConormalRelated (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : ((relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF)).val.obj
      (op T))
    (n : (etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)).val.obj (op T)) :
    Prop :=
  IsDmConormalLocalPair c T y n.down

/-- A section `y` of the restricted conormal module and a section `n` of the realization of the
conormal sheaf over an étale scheme `T` of the source chart correspond if, on a covering of `T`,
their restrictions are related. -/
@[blueprint "HodgeAtoms.IsDmConormalGraph"]
def IsDmConormalGraph (c : Chart) [IsClosedImmersion c.schemeMap] (T : c.site)
    (y : ((relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF)).val.obj
      (op T))
    (n : (etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
      c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)).val.obj (op T)) :
    Prop :=
  ∃ S ∈ schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor T,
    ∀ ⦃T' : c.site⦄ (g : T' ⟶ T), S g →
      IsDmConormalRelated c T'
        (((relativeChartRestriction c.source.object).obj
          (dmConormalModule i hX hF)).val.map g.op y)
        ((etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
          c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)).val.map g.op n)

end HodgeAtoms
