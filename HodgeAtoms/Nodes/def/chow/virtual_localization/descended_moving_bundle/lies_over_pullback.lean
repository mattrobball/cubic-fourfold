module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false
/-- The pullback of the descended conormal surjection along a factorisation of the chart
point computes the pullback along the composite arrow. -/
theorem conormalLiesOver_qc_eq {F F' X X' : StackInGroupoids.{u}}
    {tF : StackInGroupoids.Hom F F'} {tX : StackInGroupoids.Hom X X'}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom F' X'}
    {N : StackFiniteLocallyFreeModule F'}
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback tF N)}
    {Q : StackConormalSurjection f N}
    (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    {x : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor} (a₀ : x ⟶ B.u)
    (aB : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
    (bB : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
    (sqB : IsPullback B.immersion (show B.u.base ⟶ A.u.base from aB.base)
      (show B.T ⟶ A.T from bB.base) A.immersion)
    (hBval : Q₀.map B hB =
      (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from aB.base) (N.pullback A.u)
        ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
        (stackFiniteLocallyFree_trans N aB)).inv ≫
      (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from aB.base)).map (Q.map A hA) ≫
        conormalCartesianMap sqB)
    (a : (Pseudofunctor.CoGrothendieck.map tF).obj x ⟶ A.u)
    (hh : a = (Pseudofunctor.CoGrothendieck.map tF).map a₀ ≫ aB)
    {T₂ : Scheme.{u}} (smap : x.base ⟶ T₂) (hsmap : AlgebraicGeometry.IsClosedImmersion smap)
    (b₀base : T₂ ⟶ B.T)
    (sq0 : IsPullback smap (show x.base ⟶ B.u.base from a₀.base) b₀base B.immersion)
    {ρ : T₂ ⟶ A.T} (sq : IsPullback smap (show x.base ⟶ A.u.base from a.base) ρ A.immersion)
    (hρ : ρ = b₀base ≫ bB.base) :
    (dualPullbackIsoOfIso a₀.base ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
        ((stackFiniteLocallyFree_pullback tF N).pullback x)
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback tF N) a₀)).inv ≫
      (Scheme.Modules.pullback a₀.base).map (Q₀.map B hB) ≫
        @conormalCartesianMap B.u.base x.base B.T T₂ B.immersion smap a₀.base b₀base
          B.closed hsmap sq0 =
    (dualPullbackIsoOfIso a.base (N.pullback A.u) ((stackFiniteLocallyFree_pullback tF N).pullback x)
        (stackFiniteLocallyFree_trans N a)).inv ≫
      (Scheme.Modules.pullback a.base).map (Q.map A hA) ≫
        @conormalCartesianMap A.u.base x.base A.T T₂ A.immersion smap a.base ρ
          A.closed hsmap sq := by
  rw [hBval]
  simp only [stackFiniteLocallyFree_trans_pullback]
  exact dual_to_conormal_pullback_comp N ((Pseudofunctor.CoGrothendieck.map tF).map a₀) aB
    sqB sq0 a hh hρ sq (Q.map A hA)


/-- The value at a section of the pulled-back descended surjection through the intermediate
chart equals the value computed from the descended chart. -/
theorem conormalLiesOver_qc_app {F F' X X' : StackInGroupoids.{u}}
    {tF : StackInGroupoids.Hom F F'} {tX : StackInGroupoids.Hom X X'}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom F' X'}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F'}
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback tF N)}
    {Q : StackConormalSurjection f N}
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap)
    (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (a₀ : ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))) ⟶ B.u)
    (aB : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
    (bB : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
    (sqB : IsPullback B.immersion (show B.u.base ⟶ A.u.base from aB.base)
      (show B.T ⟶ A.T from bB.base) A.immersion)
    (hBval : Q₀.map B hB =
      (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from aB.base) (N.pullback A.u)
        ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
        (stackFiniteLocallyFree_trans N aB)).inv ≫
      (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from aB.base)).map (Q.map A hA) ≫
        conormalCartesianMap sqB)
    (a : (Pseudofunctor.CoGrothendieck.map tF).obj ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))) ⟶ A.u)
    (b : (Pseudofunctor.CoGrothendieck.map tX).obj
        ((Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom))) ⟶ schemePointObject A.t)
    (hh : a = (Pseudofunctor.CoGrothendieck.map tF).map a₀ ≫ aB)
    (b₀base : c.target.U ⟶ B.T)
    (sq0 : IsPullback c.schemeMap (show ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))).base ⟶ B.u.base from a₀.base) b₀base B.immersion)
    (sq : IsPullback c.schemeMap (show ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))).base ⟶ A.u.base from a.base)
      (show c.target.U ⟶ A.T from b.base) A.immersion)
    (hρ : (show c.target.U ⟶ A.T from b.base) = b₀base ≫ bB.base)
    (z : Γ(((stackFiniteLocallyFree_pullback tF N).pullback ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)))).dual.obj, ⊤))
    (σ : Γ(c.schemeMap.ker.sheaf, ⊤))
    (hs₂ : ((dualPullbackIsoOfIso a.base (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback tF N).pullback ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))))
          (stackFiniteLocallyFree_trans N a)).inv ≫
        (Scheme.Modules.pullback a.base).map (Q.map A hA) ≫
        @conormalCartesianMap A.u.base ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))).base A.T c.target.U A.immersion c.schemeMap
          a.base b.base A.closed hc sq).app ⊤ z =
      Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
        (Scheme.Hom.pullbackSections c.schemeMap c.schemeMap.ker.sheaf ⊤ σ)) :
    ((dualPullbackIsoOfIso a₀.base ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
        ((stackFiniteLocallyFree_pullback tF N).pullback ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))))
        (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback tF N) a₀)).inv ≫
      (Scheme.Modules.pullback a₀.base).map (Q₀.map B hB) ≫
        @conormalCartesianMap B.u.base ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))).base B.T c.target.U B.immersion c.schemeMap
          a₀.base b₀base B.closed hc sq0).app ⊤ z =
      Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
        (Scheme.Hom.pullbackSections c.schemeMap c.schemeMap.ker.sheaf ⊤ σ) := by
  have hqcEq := conormalLiesOver_qc_eq B hB A hA a₀ aB bB sqB hBval a hh c.schemeMap hc
    b₀base sq0 sq hρ
  exact (congrArg (fun φ => φ.app ⊤ z) hqcEq).trans hs₂

end HodgeAtoms
