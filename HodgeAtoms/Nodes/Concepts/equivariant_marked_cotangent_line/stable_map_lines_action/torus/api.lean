module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.forgetful
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.action_invariance.api
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem unliftStrongTrans_comp_nat_heq {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1,1}}
    (α : F.comp catULift.{1} ⟶ H) (δ : H ⟶ G.comp catULift.{1})
    {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b) (x y : F.obj a)
    (hx : (α.app a).toFunctor.obj x = (α.app a).toFunctor.obj y)
    (hy : (α.app b).toFunctor.obj ((F.map f).toFunctor.obj x) =
      (α.app b).toFunctor.obj ((F.map f).toFunctor.obj y))
    (hm : HEq ((α.naturality f).hom.toNatTrans.app x) ((α.naturality f).hom.toNatTrans.app y)) :
    HEq (((unliftStrongTrans (α ≫ δ)).naturality f).hom.toNatTrans.app x)
      (((unliftStrongTrans (α ≫ δ)).naturality f).hom.toNatTrans.app y) := by
  have step {u u' : H.obj a} {v v' : H.obj b} (e : u = u') (e' : v = v')
      (m : v ⟶ (H.map f).toFunctor.obj u) (n : v' ⟶ (H.map f).toFunctor.obj u')
      (h : HEq m n) :
      HEq (((δ.app b).toFunctor.map m ≫ (δ.naturality f).hom.toNatTrans.app u).down)
        (((δ.app b).toFunctor.map n ≫ (δ.naturality f).hom.toNatTrans.app u').down) := by
    subst u' v'
    cases eq_of_heq h
    rfl
  simp only [unliftStrongTrans_naturality_hom_app]
  erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app α δ f x,
    Pseudofunctor.StrongTrans.comp_naturality_hom_app α δ f y]
  exact step hx hy _ _ hm

set_option backward.isDefEq.respectTransparency false in
theorem stableMapExplicitForgetful_postcomp_obj
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (U : CategoryTheory.Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (Opposite.op U))
        (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨Opposite.op U⟩),
      ((stableMapExplicitForgetfulSlice Y n β).app ⟨Opposite.op U⟩).toFunctor.obj
        ((degreeStableMapAct Y T hT n β U g).obj ξ) =
      ((stableMapExplicitForgetfulSlice Y n β).app ⟨Opposite.op U⟩).toFunctor.obj ξ := by
  exact fun _ _ _ => rfl

set_option backward.isDefEq.respectTransparency false in
theorem stableMapExplicitForgetful_postcomp_map
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ (U : CategoryTheory.Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (Opposite.op U))
        {ξ η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨Opposite.op U⟩} (φ : ξ ⟶ η),
      HEq (((stableMapExplicitForgetfulSlice Y n β).app ⟨Opposite.op U⟩).toFunctor.map
        ((degreeStableMapAct Y T hT n β U g).map φ))
        (((stableMapExplicitForgetfulSlice Y n β).app ⟨Opposite.op U⟩).toFunctor.map φ) := by
  intro U g ξ η φ
  exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
theorem degreeForgetfulMorphism_torus_nat
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ {U' U : CategoryTheory.Over (Spec (.of ℂ))} (a : U' ⟶ U)
        (g : (yonedaGrp.obj T).obj (Opposite.op U)) (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨Opposite.op U⟩),
      HEq (((degreeForgetfulMorphism Y n β).naturality a.op.toLoc).hom.toNatTrans.app
        ((degreeStableMapAct Y T hT n β U g).obj ξ))
        (((degreeForgetfulMorphism Y n β).naturality a.op.toLoc).hom.toNatTrans.app ξ) := by
  intro U' U a g ξ
  let _ := degreeStableMapProperty_isClosed Y n β
  have ext {x y x' y' : (markedCurveFamilies.{0} n).obj ⟨op U'.left⟩}
      (hx : x = x') (hy : y = y') (m : x ⟶ y) (m' : x' ⟶ y')
      (h : HEq m.hom.iso.hom m'.hom.iso.hom) : HEq m m' := by
    subst x' y'
    exact heq_of_eq (ObjectProperty.hom_ext _ (Core.hom_ext (eq_of_heq h)))
  let α := degreeForgetfulMorphism Y n β
  let ξ' := (degreeStableMapAct Y T hT n β U g).obj ξ
  have h := Functor.congr_obj ((degreeStableMapStrictSliceAction Y T hT n β).act_pull a g) ξ
  have hd := (congrArg (fun x => (α.app ⟨op U'⟩).toFunctor.obj x) h).trans
    (Functor.congr_obj ((torusStableMapPostcompositionAction Y T hT n β).forgetful_invariant
      U' ((yonedaGrp.obj T).map a.op g))
        (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor.obj ξ))
  have hc := Functor.congr_obj ((torusStableMapPostcompositionAction Y T hT n β).forgetful_invariant U g) ξ
  refine ext hd (congrArg (((markedCurveFamilies.{0} n).map a.left.op.toLoc).toFunctor.obj) hc)
    ((α.naturality a.op.toLoc).hom.toNatTrans.app ξ')
    ((α.naturality a.op.toLoc).hom.toNatTrans.app ξ) ?_
  have he : ξ'.obj.of.obj.curve = ξ.obj.of.obj.curve := rfl
  exact congr_arg_heq (fun c => (MarkedCurveFamily.ofPointedPullbackIso a.left c).hom) he

set_option backward.isDefEq.respectTransparency false in
theorem stableMapExplicitForgetful_postcomp_nat
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ {U' U : CategoryTheory.Over (Spec (.of ℂ))} (a : U' ⟶ U)
        (g : (yonedaGrp.obj T).obj (Opposite.op U)) (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨Opposite.op U⟩),
      HEq (((stableMapExplicitForgetfulSlice Y n β).naturality a.op.toLoc).hom.toNatTrans.app
        ((degreeStableMapAct Y T hT n β U g).obj ξ))
        (((stableMapExplicitForgetfulSlice Y n β).naturality a.op.toLoc).hom.toNatTrans.app ξ) := by
  intro U' U a g ξ
  let _ := degreeStableMapProperty_isClosed Y n β
  refine unliftStrongTrans_comp_nat_heq (F := (degreeStableMapProperty Y n β).fullsubcategory)
    (G := prestableCurveStack n (Spec (.of ℂ))) (degreeForgetfulMorphism Y n β)
    (familiesToMarkedLift n (Spec (.of ℂ))) a.op.toLoc
    ((degreeStableMapAct Y T hT n β U g).obj ξ) ξ ?_ ?_
    (degreeForgetfulMorphism_torus_nat Y T hT n β a g ξ)
  · exact Functor.congr_obj
      ((torusStableMapPostcompositionAction Y T hT n β).forgetful_invariant U g) ξ
  · have h := Functor.congr_obj ((degreeStableMapStrictSliceAction Y T hT n β).act_pull a g) ξ
    exact (congrArg (fun x => ((degreeForgetfulMorphism Y n β).app ⟨op U'⟩).toFunctor.obj x) h).trans
      (Functor.congr_obj ((torusStableMapPostcompositionAction Y T hT n β).forgetful_invariant
        U' ((yonedaGrp.obj T).map a.op g))
          (((degreeStableMapProperty Y n β).fullsubcategory.map a.op.toLoc).toFunctor.obj ξ))

set_option backward.isDefEq.respectTransparency false in
theorem torusAction_comp_sliceExtensionMap_forgetful_eq_proj
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    (torusStableMapPostcompositionAction Y T hT n β).descendedAction.smul.vcomp
      (stableMapExplicitAbsoluteForgetful Y n β) =
      (groupSchemeActionProjectionPseudofunctor T.X (stableMapDMRealization Y n β)).vcomp
        (stableMapExplicitAbsoluteForgetful Y n β) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  have h := sliceExtensionActionMorphism_comp_sliceExtensionMap_eq_proj
      (T := T)
      (B := prestableCurveStack n (Spec (.of ℂ)))
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
      (degreeStableMapStrictSliceAction Y T hT n β)
      (stableMapExplicitForgetfulSlice Y n β)
      (stableMapExplicitForgetful_postcomp_obj Y T hT n β)
      (stableMapExplicitForgetful_postcomp_map Y T hT n β)
      (stableMapExplicitForgetful_postcomp_nat Y T hT n β)
  rw [(torusStableMapPostcompositionAction Y T hT n β).smul_is_descent]
  exact h

end HodgeAtoms.Stack
