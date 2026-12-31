module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.forgetComparisonEdge.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso

/-!
# Composition of the edge laws for forgetful comparisons of action quotients

From the edge law for each of two composable equivariant maps `f`, `g` and for their composite
`h` (up to an invertible modification), together with the composite isomorphism of the total
maps over the projections, the forgetful comparisons compose: there is an isomorphism
`e : map f ⋙ map g ≅ map h` satisfying the composite edge equation, and it is vertical over
the base.
-/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Abstract composition of two edge laws: given three composable total functors and vertical
isomorphisms satisfying the edge laws at both ends, the composite isomorphism obtained by
cancelling the fully faithful functor `EZ` satisfies the composite edge law. -/
theorem exists_edge_comp_abstract
    {X0 Y0 Z0 TX TY TZ G0 : Type*}
    [Category X0] [Category Y0] [Category Z0]
    [Category TX] [Category TY] [Category TZ] [Category G0]
    (s1 : X0 ⥤ Y0) (s2 : Y0 ⥤ Z0) (s3 : X0 ⥤ Z0)
    (EX : X0 ⥤ TX) (EY : Y0 ⥤ TY) (EZ : Z0 ⥤ TZ)
    (T1 : TX ⥤ TY) (T2 : TY ⥤ TZ) (T3 : TX ⥤ TZ)
    (qX : X0 ⥤ G0) (qY : Y0 ⥤ G0) (qZ : Z0 ⥤ G0) (U : TZ ⥤ G0)
    (bX : qX ≅ EX ⋙ T3 ⋙ U) (bY : qY ≅ EY ⋙ T2 ⋙ U) (bZ : qZ ≅ EZ ⋙ U)
    (d1 : s1 ⋙ qY ≅ qX) (d2 : s2 ⋙ qZ ≅ qY) (d3 : s3 ⋙ qZ ≅ qX)
    (a1 : s1 ⋙ EY ≅ EX ⋙ T1) (a2 : s2 ⋙ EZ ≅ EY ⋙ T2) (a3 : s3 ⋙ EZ ≅ EX ⋙ T3)
    (t : T1 ⋙ T2 ≅ T3)
    (h1 : ∀ x : X0, d1.hom.app x ≫ bX.hom.app x =
      bY.hom.app (s1.obj x) ≫ U.map (T2.map (a1.hom.app x)) ≫ U.map (t.hom.app (EX.obj x)))
    (h2 : ∀ x : Y0, d2.hom.app x ≫ bY.hom.app x =
      bZ.hom.app (s2.obj x) ≫ U.map (a2.hom.app x))
    (h3 : ∀ x : X0, d3.hom.app x ≫ bX.hom.app x =
      bZ.hom.app (s3.obj x) ≫ U.map (a3.hom.app x))
    [EZ.Full] [EZ.Faithful] :
    ∃ e : s1 ⋙ s2 ≅ s3, ∀ x : X0,
      qZ.map (e.hom.app x) ≫ d3.hom.app x = d2.hom.app (s1.obj x) ≫ d1.hom.app x := by
  let N : (s1 ⋙ s2) ⋙ EZ ≅ s3 ⋙ EZ :=
    Functor.associator s1 s2 EZ ≪≫ Functor.isoWhiskerLeft s1 a2 ≪≫
      (Functor.associator s1 EY T2).symm ≪≫ Functor.isoWhiskerRight a1 T2 ≪≫
      Functor.associator EX T1 T2 ≪≫ Functor.isoWhiskerLeft EX t ≪≫ a3.symm
  let e : s1 ⋙ s2 ≅ s3 := Functor.fullyFaithfulCancelRight EZ N
  have hn : ∀ x : X0, EZ.map (e.hom.app x) ≫ a3.hom.app x =
      a2.hom.app (s1.obj x) ≫ T2.map (a1.hom.app x) ≫ t.hom.app (EX.obj x) := by
    intro x
    have hmap : EZ.map (e.hom.app x) = N.hom.app x := by
      rw [Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
    rw [hmap]
    have hN : N.hom.app x =
        (a2.hom.app (s1.obj x) ≫ T2.map (a1.hom.app x) ≫ t.hom.app (EX.obj x)) ≫
          a3.inv.app x := by
      simp [N]
    rw [hN, Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  refine ⟨e, fun x => ?_⟩
  apply (cancel_mono (bX.hom.app x)).mp
  have hL : (qZ.map (e.hom.app x) ≫ d3.hom.app x) ≫ bX.hom.app x =
      bZ.hom.app ((s1 ⋙ s2).obj x) ≫ U.map (a2.hom.app (s1.obj x)) ≫
        U.map (T2.map (a1.hom.app x)) ≫ U.map (t.hom.app (EX.obj x)) := by
    rw [Category.assoc, h3 x, ← Category.assoc, bZ.hom.naturality (e.hom.app x), Category.assoc]
    rw [show (EZ ⋙ U).map (e.hom.app x) = U.map (EZ.map (e.hom.app x)) from rfl]
    rw [← Functor.map_comp, hn x]
    simp only [Functor.map_comp]
  have hR : (d2.hom.app (s1.obj x) ≫ d1.hom.app x) ≫ bX.hom.app x =
      bZ.hom.app ((s1 ⋙ s2).obj x) ≫ U.map (a2.hom.app (s1.obj x)) ≫
        U.map (T2.map (a1.hom.app x)) ≫ U.map (t.hom.app (EX.obj x)) := by
    rw [Category.assoc, h1 x, ← Category.assoc, h2 (s1.obj x)]
    simp only [Category.assoc]
    rfl
  rw [hL, hR]

/-- The forgetful comparisons compose: from the edge laws for `f`, `g` and `h` and the
composite isomorphism of total maps there is an isomorphism of total functors
`map f ⋙ map g ≅ map h` satisfying the composite edge law, and it is vertical. -/
theorem stackActionQuotientSliceForgetComparison_comp
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (C : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (f : A.action ⟶ B.action) (g : B.action ⟶ C.action) (h : A.action ⟶ C.action)
    (cell : f ≫ g ≅ h) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B f) ⋙
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G Y Z B C g) ≅
        Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Z A C h),
      (∀ x, (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Z C)).map
            (e.hom.app x) ≫
          (stackActionQuotientSliceForgetComparison G X Z A C h).hom.app x =
        (stackActionQuotientSliceForgetComparison G Y Z B C g).hom.app
            ((Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B f)).obj x) ≫
          (stackActionQuotientSliceForgetComparison G X Y A B f).hom.app x) ∧
      (∀ x, (Pseudofunctor.CoGrothendieck.forget
            (stackActionQuotientSlicePresentation G Z C).1).map (e.hom.app x) = 𝟙 x.base) := by
  obtain ⟨a1, ha1⟩ := stackActionQuotientSliceForgetComparison_edge G X Y A B f
  obtain ⟨a2, ha2⟩ := stackActionQuotientSliceForgetComparison_edge G Y Z B C g
  obtain ⟨a3, ha3⟩ := stackActionQuotientSliceForgetComparison_edge G X Z A C h
  obtain ⟨t, ht⟩ := stackActionQuotientTotalMap_comp_iso_U G f g h cell
  let PX := stackActionQuotientSlicePresentation G X A
  let PY := stackActionQuotientSlicePresentation G Y B
  let PZ := stackActionQuotientSlicePresentation G Z C
  let s1 := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B f)
  let s2 := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G Y Z B C g)
  let s3 := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Z A C h)
  let EX := PX.2.val.functor
  let EY := PY.2.val.functor
  let EZ := PZ.2.val.functor
  let T1 := stackActionQuotientTotalMap G f
  let T2 := stackActionQuotientTotalMap G g
  let T3 := stackActionQuotientTotalMap G h
  let qX := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A)
  let qY := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Y B)
  let qZ := Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G Z C)
  let bX := stackActionQuotientSlicePresentationForgetIso G X A
  let bY := stackActionQuotientSlicePresentationForgetIso G Y B
  let bZ := stackActionQuotientSlicePresentationForgetIso G Z C
  let d1 := stackActionQuotientSliceForgetComparison G X Y A B f
  let d2 := stackActionQuotientSliceForgetComparison G Y Z B C g
  let d3 := stackActionQuotientSliceForgetComparison G X Z A C h
  have h1 : ∀ x : PX.1.CoGrothendieck, d1.hom.app x ≫ bX.hom.app x =
      bY.hom.app (s1.obj x) ≫ (actionQuotientForgetBG G C).map (T2.map (a1.hom.app x)) ≫
        (actionQuotientForgetBG G C).map (t.hom.app (EX.obj x)) := by
    intro x
    let X := (actionQuotientForgetBG G C).map (T2.map (a1.hom.app x))
    let Y := (actionQuotientForgetBG G C).map (t.hom.app (EX.obj x))
    have hA : (Pseudofunctor.CoGrothendieck.forget
        (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G B).toPseudofunctor.comp
          (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')).map (a1.hom.app x) = X := rfl
    have hY : X ≫ Y = X :=
      (congrArg (fun z => X ≫ z) (ht (EX.obj x))).trans (Category.comp_id X)
    have hstep1 : d1.hom.app x ≫ bX.hom.app x =
        bY.hom.app (s1.obj x) ≫ X :=
      (ha1 x).trans (congrArg (fun z => bY.hom.app (s1.obj x) ≫ z) hA)
    have hstep2 : bY.hom.app (s1.obj x) ≫ X =
        bY.hom.app (s1.obj x) ≫ (X ≫ Y) :=
      congrArg (fun z => bY.hom.app (s1.obj x) ≫ z) hY.symm
    dsimp only [X, Y] at hstep1 hstep2 ⊢
    exact hstep1.trans hstep2
  have h2 : ∀ x : PY.1.CoGrothendieck, d2.hom.app x ≫ bY.hom.app x =
      bZ.hom.app (s2.obj x) ≫ (actionQuotientForgetBG G C).map (a2.hom.app x) :=
    fun x => ha2 x
  have h3 : ∀ x : PX.1.CoGrothendieck, d3.hom.app x ≫ bX.hom.app x =
      bZ.hom.app (s3.obj x) ≫ (actionQuotientForgetBG G C).map (a3.hom.app x) :=
    fun x => ha3 x
  obtain ⟨e, he⟩ := exists_edge_comp_abstract s1 s2 s3 EX EY EZ T1 T2 T3 qX qY qZ
    (actionQuotientForgetBG G C) bX bY bZ d1 d2 d3 a1 a2 a3 t h1 h2 h3
  refine ⟨e, he, fun x => ?_⟩
  have hfin := congrArg
    (fun m => (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).map m)
    (he x)
  simp only [Functor.map_comp] at hfin
  rw [stackActionQuotientSliceForgetComparison_base G X Z A C h x,
    stackActionQuotientSliceForgetComparison_base G Y Z B C g (s1.obj x),
    stackActionQuotientSliceForgetComparison_base G X Y A B f x] at hfin
  have ha : ((Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).map
      (qZ.map (e.hom.app x))) = (e.hom.app x).base := by
    rw [Pseudofunctor.CoGrothendieck.forget_map]
    rw [Pseudofunctor.CoGrothendieck.map_map_base]
  rw [ha] at hfin
  have hbase : (e.hom.app x).base = 𝟙 x.base :=
    (Category.comp_id _).symm.trans (hfin.trans (Category.id_comp _))
  exact (Pseudofunctor.CoGrothendieck.forget_map _ _).trans hbase

end HodgeAtoms.Stack
