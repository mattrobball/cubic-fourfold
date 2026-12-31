module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_pullback_restrict_app
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

universe u
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation3 (prettyPrint := false) "point(" C ")" =>
  (CoGrothendieck.map (C).object.v).obj
    (schemePointObject (X := ofAlgSpace (C).object.V) (T := (C).U) (ofPresheafHom (C).chart.inv.hom))
local notation3 (prettyPrint := false) "elem(" C ")" =>
  Functor.elementsMk (C).object.V.obj (op (C).U) ((C).chart.inv.hom.app (op (C).U) (𝟙 (C).U))

/-- A family representing a conormal class on a chart evaluates after restriction
to the pullback of that class on a refining chart. -/
theorem conormal_pullback_restrict_chart {P Z : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom P Z} {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (N : StackFiniteLocallyFreeModule P) (Q : StackConormalSurjection j N)
    (c d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ))
    [AlgebraicGeometry.IsClosedImmersion c.schemeMap] [AlgebraicGeometry.IsClosedImmersion d.schemeMap]
    (r : d.target.object ⟶ c.target.object) (v : d.source.object ⟶ c.source.object)
    (u : point(d.source) ⟶ point(c.source)) (hu : u.base = dmEtaleChartMap v)
    (sq : IsPullback d.schemeMap (dmEtaleChartMap v) (dmEtaleChartMap r) c.schemeMap)
    (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (a : point(c.source) ⟶ B.u) (b : point(c.target) ⟶ schemePointObject B.t)
    (sqP : IsPullback c.schemeMap a.base b.base B.immersion)
    (sqD : IsPullback d.schemeMap (u ≫ a).base (dmEtaleChartMap r ≫ b.base) B.immersion) :
    let D := stackFiniteLocallyFree_dual N
    let qc := (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).inv ≫
      (Scheme.Modules.pullback a.base).map (Q.map B hB) ≫ conormalCartesianMap sqP
    let qb := (dualPullbackIsoOfIso (u ≫ a).base _ _ (stackFiniteLocallyFree_trans N (u ≫ a))).inv ≫
      (Scheme.Modules.pullback (u ≫ a).base).map (Q.map B hB) ≫ conormalCartesianMap sqD
    ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
      (z : Γ((N.pullback point(c.source)).dual.obj, ⊤)) (σ : Γ(c.schemeMap.ker.sheaf, ⊤)),
      ((stackFiniteLocallyFree_etalePresheaf D.carrier).map v.op s).1 elem(d.source) =
        D.carrier.val.presheaf.map u.op (s.1 elem(c.source)) →
      ((D.pullbackIso point(c.source)).hom.app (op (Over.mk (𝟙 point(c.source))))).hom
        (s.1 elem(c.source)) =
        Scheme.Hom.pullbackSections (𝟙 c.source.U) (N.pullback point(c.source)).dual.obj ⊤ z →
      qc.app ⊤ z = Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
        (c.schemeMap.pullbackSections c.schemeMap.ker.sheaf ⊤ σ) →
      qb.app ⊤ (((stackFiniteLocallyFree_etalePresheaf D.carrier).map v.op s).1 elem(d.source)) =
        (conormalCartesianMap sq).app ⊤
          ((dmEtaleChartMap v).pullbackSections c.schemeMap.conormal.obj ⊤
            (Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
              (c.schemeMap.pullbackSections c.schemeMap.ker.sheaf ⊤ σ))) := by
  intro D qc qb s z σ hs hsP hqcP
  have hz : s.1 elem(c.source) = z := by
    have h := (dual_chart_eval N point(c.source) (s.1 elem(c.source))).symm.trans hsP
    have he := congrArg ((Scheme.Modules.pullbackId c.source.U).hom.app
      (N.pullback point(c.source)).dual.obj |>.app ⊤) h
    exact (Scheme.Hom.pullbackSections_id _ _ _).symm.trans
      (he.trans (Scheme.Hom.pullbackSections_id _ _ _))
  have hr := conormal_pullback_restrict_app N u a hu sqP sq (u ≫ a) rfl rfl sqD (Q.map B hB) z
  have ht := hs.trans (congrArg (D.carrier.val.presheaf.map u.op) hz)
  exact (congrArg (qb.app ⊤) ht).trans (hr.trans
    (congrArg (fun t => (conormalCartesianMap sq).app ⊤
      ((dmEtaleChartMap v).pullbackSections c.schemeMap.conormal.obj ⊤ t)) hqcP))

end HodgeAtoms
