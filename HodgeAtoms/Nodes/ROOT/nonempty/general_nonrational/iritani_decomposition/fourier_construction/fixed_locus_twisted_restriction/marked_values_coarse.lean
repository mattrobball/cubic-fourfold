module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization.api

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory Classical
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "V" => Over.mk (𝟙 S)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)

theorem markedValuesCoarse (Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T)
    [ModObj (T).X Y.over] (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ {L : StackOver S} (r : StackOver.Hom L X.toStackOver)
      {c : ConnectedComponents (StackPoints L.X)}
      (I : FixedComponentLocalizationInclusion X r c)
      {U : Over (AlgSpace.ofScheme.obj S)}
      (π : StackOver.Hom (StackOver.ofSlice I.stack.val I.stack.property.1 I.stack.property.2)
        (StackOver.ofAlgSpace U))
      (hcoarse : coarseModuliSpaceDMStack _ I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
      {M : StackOver S} (ρF : StackOver.Hom M
        (StackOver.ofSlice I.stack.val I.stack.property.1 I.stack.property.2))
      (Z : Over S) (u : StackOver.Hom Rep(Z) M) (aZ : (Over.post AlgSpace.ofScheme).obj Z ⟶ U)
      (_ha : HodgeAtoms.Stack.ofPresheafHom aZ.left.hom = (u.left.vcomp ρF.left).vcomp π.left)
      (w : ComplexPoint Z) (x : I.stack.val.obj ⟨op V⟩)
      (_hx : ((ρF.left.app ⟨op S⟩).toFunctor.obj
        ((u.left.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)) = SliceExtension.mk (𝟙 S) x)
      (y : X.stack.val.obj ⟨op V⟩)
      (_hy : HEq y ((I.equivariant.app ⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj
        (op V)⟩).toFunctor.obj x)),
      let E := stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) i
      let fev := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ r E)
      let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
      (show ComplexPoint Y.over from markedMapMark n i y.obj) =
        (cmp.symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver I.isDM π hcoarse fev).val).hom)
            ((complexAlgebraicSpaceSchemeMap Z aZ).hom w) := by
  intro X L r c I U π hcoarse M ρF Z u aZ ha w x hx y hy E fev cmp
  let tF := (ρF.left.app ⟨op S⟩).toFunctor.obj ((u.left.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)
  let := degreeStableMapProperty_isClosed Y n β
  have hptfev : pt (yoneda.obj Y.over.left) ((fev.left.app ⟨op S⟩).toFunctor.obj tF) =
      (markedMapMark n i y.obj).left := by
    have ht : tF = SliceExtension.mk (𝟙 S) x := hx
    rw [ht]
    obtain ⟨φ⟩ := fixedComponent_evaluation_hom
      (W := (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y.over)).X)
      X r I E.left S (𝟙 S) x y hy
    have he : pt (yoneda.obj Y.over.left) ((E.left.app ⟨op S⟩).toFunctor.obj
        ((inclFibre (F := X.stack.val) S (𝟙 S)).obj y)) =
        (degreeEvaluationOver Y n β V i y).left :=
      congrArg (pt (yoneda.obj Y.over.left))
        (eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β (𝟙 T) i V y))
    rw [degreeEvaluationOver_eq_markedMapMark] at he
    exact (hom_eq (yoneda.obj Y.over.left) φ).symm.trans he
  have hpt2 : pt U.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj tF) =
      aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) := by
    have h2 := congrArg (fun t => ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩)) ha
    have hpt := congrArg (pt U.left.obj) h2.symm
    have hmap : aZ.left.hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) =
        pt U.left.obj ((ofPresheafHom aZ.left.hom).app ⟨op S⟩ |>.toFunctor.obj ⟨⟨w.left⟩⟩) := by
      congr 1
    exact hpt.trans hmap.symm
  have hxU : U.hom.hom.app (op S)
      (pt U.left.obj ((π.left.app ⟨op S⟩).toFunctor.obj tF)) = 𝟙 S := by
    rw [hpt2]
    have hw1 : ((aZ.left ≫ U.hom).hom.app (op S)
        (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left)) :
        S ⟶ S) = 𝟙 S := by
      rw [Over.w aZ]
      have hnat := ConcreteCategory.congr_hom
        (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.naturality w.left.op) (𝟙 Z.left)
      change (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.app (op S)
          (((Over.post AlgSpace.ofScheme).obj Z).left.obj.map w.left.op (𝟙 Z.left))) =
        (yoneda.obj S).map w.left.op
          (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.app (op Z.left) (𝟙 Z.left)) at hnat
      rw [hnat]
      have hid : (((Over.post AlgSpace.ofScheme).obj Z).hom.hom.app (op Z.left)
          (𝟙 Z.left)) =
          (yoneda.map Z.hom).app (op Z.left) (𝟙 Z.left) := by simp
      rw [hid]
      simp [w.w]
    exact hw1
  have hevpt := coarseModuliFactorOver_ev_pt_schemeMap I.isDM π hcoarse tF hxU aZ w hpt2
    Y.over fev
  apply Over.OverMorphism.ext
  exact hptfev.symm.trans hevpt

end HodgeAtoms
