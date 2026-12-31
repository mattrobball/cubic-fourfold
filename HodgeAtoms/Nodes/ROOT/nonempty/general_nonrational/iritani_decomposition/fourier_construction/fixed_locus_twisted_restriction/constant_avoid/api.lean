module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_injective_of_closed
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.stable_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_equiv.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import all HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import TauCeti.CategoryTheory.Discrete.Basic

public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

theorem bigJFixed_component_unique {X Y A B : StackInGroupoids.{0}}
    (e : StackInGroupoids.Hom X Y) (he : Function.Injective (stackPointsMap e))
    (a : StackInGroupoids.Hom A X) (b : StackInGroupoids.Hom B X)
    {c d : ConnectedComponents (StackPoints X)}
    (ha : IsStackConnectedComponentInclusion a c) (hb : IsStackConnectedComponentInclusion b d)
    (x : A.toSchPseudofunctor.obj ⟨op S⟩) (y : B.toSchPseudofunctor.obj ⟨op S⟩)
    (h : ((a.vcomp e).app ⟨op S⟩).toFunctor.obj x = ((b.vcomp e).app ⟨op S⟩).toFunctor.obj y) :
    c = d := by
  have hS : IsSpecOfField S := ⟨CommRingCat.of ℂ, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let p : StackPoints A := Quot.mk _ ⟨S,hS,x⟩
  let q : StackPoints B := Quot.mk _ ⟨S,hS,y⟩
  let ap : StackPoints X := stackPointsMap a p
  let bq : StackPoints X := stackPointsMap b q
  have hc : ConnectedComponents.mk ap = c := by
    have hr := isStackConnectedComponentInclusion_range_eq ha
    exact (Set.ext_iff.mp hr ap).mp ⟨p,rfl⟩
  have hd : ConnectedComponents.mk bq = d := by
    have hr := isStackConnectedComponentInclusion_range_eq hb
    exact (Set.ext_iff.mp hr bq).mp ⟨q,rfl⟩
  suffices heq : ap = bq from hc.symm.trans ((congrArg ConnectedComponents.mk heq).trans hd)
  apply he
  refine (congrFun (stackPointsMap_comp_of_iso a e (a.vcomp e) (Iso.refl _)) p).trans
    (Eq.trans ?_ (congrFun (stackPointsMap_comp_of_iso b e (b.vcomp e) (Iso.refl _)) q).symm)
  unfold p q
  rw [stackPointsMap_mk, stackPointsMap_mk, h]

theorem bigJFixed_constant_avoid (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (i : F.over ⟶ Y.over) (hT : IsSplitTorusOver T) :
    let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      (I : ∀ c, FixedComponentLocalizationInclusion X R.toOriginalOver c),
      let G := fun c => StackOver.ofSlice (I c).stack.val (I c).stack.property.1 (I c).stack.property.2
      let E := R.toOriginalOver.left.vcomp (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left
      ∀ (d) (w : (G d).X.toSchPseudofunctor.obj ⟨op F.over.left⟩),
        HEq ((((I d).component.left.vcomp E).app ⟨op F.over.left⟩).toFunctor.obj w)
          (ULift.up (Discrete.mk i.left) : ULift.{1} (Discrete (F.over.left ⟶ Y.scheme))) →
      ∀ c, c ≠ d →
      ∀ (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom (G c) (StackOver.ofAlgSpace U))
        (hc : coarseModuliSpaceDMStack (G c) (I c).isDM.1 (I c).isDM.2.1 (I c).isDM.2.2 U.left π.left),
        let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
        let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
          R.toOriginalOver (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0)
        let f := (coarseModuliFactorOver (I c).isDM π hc
          (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)).val
        ∀ u q, Point.map i q ≠ cmp.symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map f).hom u := by
  intro X
  let _ := (torusReparametrizations_isFiltered hT).1
  intro R I G E d w hw c hne U π hc p cmp mark f u q heq
  have him : complexAlgebraicSpaceSchemeMap Y.over (𝟙 _) (Point.map i q) ∈
      Set.range (complexAlgebraicSpaceRealization.map f) := by
    refine ⟨u,?_⟩
    rw [heq]
    exact (cmp.apply_symm_apply _).symm
  obtain ⟨z,hz⟩ := coarseModuliFactorOver_lift (I c).isDM π hc Y.over
    (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ (I c).component mark)
    (Point.map i q) him
  let m := stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0
  have hm : Function.Injective (stackPointsMap m.left) := by
    apply stackPointsMap_injective_of_fullyFaithful
    intro V
    have : (m.left.app ⟨op V⟩).toFunctor.IsEquivalence := bigJFixed_evaluation_equiv Y T hT (𝟙 T) 0 V
    exact Functor.FullyFaithful.ofFullyFaithful _
  have hinj : Function.Injective (stackPointsMap E) := by
    rw [← stackPointsMap_comp_of_iso R.toOriginalOver.left m.left E (Iso.refl _)]
    exact hm.comp (bigJFixed_evaluation_injective_of_closed X hT R
      (stableMapFixedStack_closedImmersion 1 Y 3 0 R))
  let a := (I d).component.left.vcomp E
  let v := ((G d).X.toSchPseudofunctor.map q.left.op.toLoc).toFunctor.obj w
  apply hne
  refine bigJFixed_component_unique E hinj _ _ (I c).isComponent (I d).isComponent z v ?_
  have thin {p q : ULift.{1} (Discrete (S ⟶ Y.scheme))} (g : p ⟶ q) : p = q :=
    IsDiscrete.eq_of_hom g
  have hn := thin ((a.naturality q.left.op.toLoc).hom.toNatTrans.app w)
  have hw' : (a.app ⟨op F.over.left⟩).toFunctor.obj w =
      (ULift.up (Discrete.mk i.left) : ULift.{1} (Discrete (F.over.left ⟶ Y.scheme))) := eq_of_heq hw
  change (a.app ⟨op S⟩).toFunctor.obj v =
    (((StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y.over)).X.toSchPseudofunctor.map
      q.left.op.toLoc).toFunctor.obj ((a.app ⟨op F.over.left⟩).toFunctor.obj w)) at hn
  rw [hw'] at hn
  refine Eq.trans ?_ hn.symm
  exact ULift.ext (Discrete.ext hz)

end HodgeAtoms
