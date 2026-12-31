module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The identity chart over the trivialization open lies in the domain of the pulled
representative. -/
@[blueprint "section_order_chart_data_pulled_chart_mem"]
theorem sectionOrderChartPulled_chartMem
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D)
    (c2 : sectionOrderChartTrivialization Y W a M s hs D c) :
    let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    let V := zariskiRestrictionObj (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale c2.O
    ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme (schemeStack c.U) T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈
        (rationalSectionRepresentative.pullback c.p c.hSchemeDM
          a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense c2.sRep).1.1 := by
  intro q V T g t
  have hCarrier := rationalSectionRepresentative.pullback_domain c.p c.hSchemeDM
    a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense c2.sRep
  rw [hCarrier, Set.mem_preimage]
  rw [c.hfPtsEq T
    (Pseudofunctor.StrongTrans.vcomp
      (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t]
  let V' := zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp c2.O
  have hVV : V.V = V'.V := rfl
  cases hVV.symm
  have hChart := c2.hChartMem T g t
  dsimp only [V, q]
  convert hChart using 1
  change StackPoints.ofScheme _ t = StackPoints.ofScheme _ t
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
  let A : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let P := c.p
  let C : (ofAlgSpace V.V).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map c2.O.ι)
  let I := Pseudofunctor.StrongTrans.id (schemeStack c.U).toSchPseudofunctor
  let hSub := Pseudofunctor.StrongTrans.associator C I P ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) C
      (Pseudofunctor.StrongTrans.leftUnitor P)
  let hComp := Pseudofunctor.StrongTrans.associator A (Pseudofunctor.StrongTrans.vcomp C I) P ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) A hSub
  let x := (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from
    { down := { as := 𝟙 T } })
  have hIso :
      (((Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp A V.v) P).app
        (.mk (op T))).toFunctor.obj x) ≅
      (((Pseudofunctor.StrongTrans.vcomp A
          V'.v).app (.mk (op T))).toFunctor.obj x) := by
    exact Iso.mk
        ((hComp.hom.as.app (.mk (op T))).toNatTrans.app x)
        ((hComp.inv.as.app (.mk (op T))).toNatTrans.app x)
        (by
          have h := congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x)
            hComp.hom_inv_id
          exact h)
        (by
          have h := congrArg (fun m => (m.as.app (.mk (op T))).toNatTrans.app x)
            hComp.inv_hom_id
          exact h)
  exact HodgeAtoms.Stack.coarseGenericPoint_eq_of_iso _ _ hIso t

end HodgeAtoms.Stack.IntegralSubstack
