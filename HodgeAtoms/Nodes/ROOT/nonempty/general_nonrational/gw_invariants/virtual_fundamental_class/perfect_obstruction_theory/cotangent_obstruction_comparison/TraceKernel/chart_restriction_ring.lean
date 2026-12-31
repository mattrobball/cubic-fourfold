module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.chart_induced_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- The chart inverse image on commutative rings is the restriction to
the slice followed by the dense chart equivalence, with the underlying
comparison fixed by the formula for section pairs. -/
theorem traceKernel_chart_restriction_ring (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    let x := Z.v
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (algebraicSpace_isDeligneMumford Z.V)
    ∀ (hDense : (sliceChartFunctor hY Z).IsDenseSubsite K (J.over Z)),
    letI := hDense
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    ∃ e : η.geometric.L ≅ J.overPullback (Type (u + 1)) Z ⋙ F,
      (∀ (M : Sheaf J (Type (u + 1)))
        (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (a : M.obj.obj (op V))
        (s : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W)),
        let α := e.hom.app M
        let mate := η.geometric.adj.homEquiv M _ α
        (mate.hom.app (op V) a).hom.app (op W) s =
          M.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) ∧
    let G := (sliceChartFunctor hY Z).sheafPushforwardContinuous CommRingCat.{u+1} K (J.over Z)
    ∃ r : Sheaf.ringedInverseImage η.geometric ≅ J.overPullback CommRingCat.{u+1} Z ⋙ G,
      ∀ (A : Sheaf J CommRingCat.{u+1}) (U : (AlgebraicSpaceEtaleObject
        (ofAlgSpace Z.V).toSchPseudofunctor)ᵒᵖ) (s : ((Sheaf.ringedInverseImage η.geometric).obj A).obj.obj U),
        (r.hom.app A).hom.app U s =
          (e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj A)).hom.app U s := by
  intro x J K η hDense
  let := hDense
  obtain ⟨e,hsec,_⟩ := chartInducedRestriction hY Z hDense
  refine ⟨e,hsec,?_⟩
  let H := sliceChartFunctor hY Z ⋙ Over.forget Z
  let : H.IsContinuous K J := Functor.isContinuous_comp (sliceChartFunctor hY Z) (Over.forget Z) K (J.over Z) J
  let hL : η.geometric.L ≅ H.sheafPushforwardContinuous (Type (u+1)) K J := e
  let r : Sheaf.ringedInverseImage η.geometric ≅ H.sheafPushforwardContinuous CommRingCat.{u+1} K J :=
    NatIso.ofComponents (fun A => ringedInverseImageIsoOfIso η.geometric H A hL)
      (by
        intro X Y g
        apply Sheaf.hom_ext
        ext U s
        refine (ringedInverseImageIsoOfIso_hom_app η.geometric H Y hL U
          (((Sheaf.ringedInverseImage η.geometric).map g).hom.app U s)).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => (g.hom.app (H.op.obj U)) z)
          (ringedInverseImageIsoOfIso_hom_app η.geometric H X hL U s).symm)
        exact ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
            (hL.hom.naturality ((Sheaf.sheafCommRingEquivCommRingObj J).functor.map g).hom)) U) s)
  exact ⟨r,fun A U s => ringedInverseImageIsoOfIso_hom_app η.geometric H A hL U s⟩

end HodgeAtoms.Stack
