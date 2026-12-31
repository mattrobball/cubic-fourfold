module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.constant_avoid.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.const_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] CategoryTheory.uliftCategory

/-- On arbitrary test schemes, the marked evaluation of a fixed family is unchanged under each
constant element of the original torus. -/
theorem bigJFixed_family_fixed (Y : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (hT : IsSplitTorusOver T)
    (b : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b}) :
    letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT 3 0 (𝟙 T)
    letI := (torusReparametrizations_isFiltered hT).1
    ∀ (R : ReparametrizedHomotopyFixedData X.stack X.action)
      {c} (I : FixedComponentLocalizationInclusion X R.toOriginalOver c)
      (Z : Scheme.{0}) (v : (StackOver.ofSlice I.stack.val I.stack.property.1
        I.stack.property.2).X.toSchPseudofunctor.obj ⟨op Z⟩) (t : 𝟙_ (Over S) ⟶ (T₀).X),
      let e := I.component.left.vcomp (R.toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left)
      let j := ((e.app ⟨op Z⟩).toFunctor.obj v).down.as
      j ≫ ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left = j := by
  intro X R c I Z v t
  letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
  letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  obtain ⟨g, q, hq⟩ := exists_inclFibre_obj_eq v
  let U : Over S := Over.mk g
  let τ : T ⟶ T₀ :=
    TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
        (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
          (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)
  let φ : (T).X ⟶ (T₀).X := (b.val ≫ τ).hom.hom
  obtain ⟨s, hs0⟩ := bigJFixed_const_lift b t
  have hs : s ≫ φ = t := hs0
  set gT : U ⟶ (T).X := SemiCartesianMonoidalCategory.toUnit U ≫ s with hgTdef
  set qT := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U) with hqTdef
  set ξ := ((I.equivariant.app ⟨qT⟩).toFunctor.obj q) with hξdef
  obtain ⟨e, he_mark, he_map⟩ := bigJFixed_family_lift 1 Y hT 3 0 I U q gT
  letI := (torusReparametrizations_isFiltered hT).1
  have hj : (((I.component.left.vcomp (R.toOriginalOver.left.vcomp
        (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left)).app ⟨op Z⟩).toFunctor.obj v).down.as =
      (degreeEvaluationOver Y 3 0 U 0 ξ).left := by
    have hthin : (((I.component.left.vcomp (R.toOriginalOver.left.vcomp
          (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left)).app ⟨op Z⟩).toFunctor.obj v) =
        (((stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left.app ⟨op Z⟩).toFunctor.obj
          ((inclFibre (F := X.stack.val) Z g).obj ξ)) := by
      rw [← hq]
      obtain ⟨m⟩ := fixedComponent_evaluation_hom X R.toOriginalOver I
        (stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left Z g q ξ HEq.rfl
      exact (IsDiscrete.eq_of_hom (C := ULift.{1} (Discrete (Z ⟶ Y.scheme))) m).symm
    have hE2 : (((stableMapMarkedEvaluationOver Y T hT 3 0 (𝟙 T) 0).left.app ⟨op Z⟩).toFunctor.obj
          ((inclFibre (F := X.stack.val) Z g).obj ξ)) =
        ULift.up (Discrete.mk (degreeEvaluationOver Y 3 0 U 0 ξ).left) :=
      eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT 3 0 (𝟙 T) 0 U ξ)
    rw [hthin, hE2]
  have hmark : (degreeEvaluationOver Y 3 0 U 0 ξ).left =
      ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map ≫
        Limits.pullback.fst Y.structureMap U.hom := by
    change (ULift.down (((evaluationMorphisms Y 3 0 0).app ⟨op U⟩).toFunctor.obj ξ)).as = _
    let tsec := ((universalSections Y 3 0 0).app ⟨op U⟩).toFunctor.obj ξ
    change yoneda.preimage (tsec.snd.val.section_.hom ≫ tsec.iso.inv.hom.iso.hom.1.left.hom) ≫
        tsec.fst.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap U.hom = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Limits.pullback.fst Y.structureMap U.hom)
        (universalSections_eval_section Y 3 0 0 U ξ)).trans (Category.assoc _ _ _))
  have hfin : (degreeEvaluationOver Y 3 0 U 0 ξ).left ≫
      ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left =
      (degreeEvaluationOver Y 3 0 U 0 ξ).left := by
    let P : Over S := Over.mk (Limits.pullback.snd Y.structureMap U.hom ≫ U.hom)
    let qπ : P ⟶ U := Over.homMk (Limits.pullback.snd Y.structureMap U.hom)
    let y : P ⟶ Y.over := Over.homMk (Limits.pullback.fst Y.structureMap U.hom) Limits.pullback.condition
    have hfst : ((TargetPresheafAction.ofModObj (T) Y.over).act U gT).hom ≫
        Limits.pullback.fst Y.structureMap U.hom =
        ((qπ ≫ gT) • y).left := ofModObj_act_fst (T) Y.over U gT
    have hmf : ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map =
        (ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map) ≫
          ((TargetPresheafAction.ofModObj (T) Y.over).act U gT).hom := by
      calc ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map
          = (ξ.obj.of.obj.curve.marking 0 ≫ e.hom.hom) ≫ ξ.obj.of.obj.map := by
            rw [he_mark 0]
        _ = (ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map) ≫
              ((TargetPresheafAction.ofModObj (T) Y.over).act U gT).hom := by
            simp only [Category.assoc]
            exact congrArg (ξ.obj.of.obj.curve.marking 0 ≫ ·) he_map
    have hconv : ((qπ ≫ gT) • y) = (((qπ ≫ gT) ≫ φ) • y) := by
      have hγ : (liftedTorusModObj Y.over).smul =
          MonoidalLeftActionStruct.actionHomLeft τ.hom.hom Y.over ≫
            @ModObj.smul _ _ _ _ _ _ (T₀).X _ Y.over inferInstance := by
        rw [liftedTorusModObj_def]
        exact Mod.scalarRestriction_smul τ.hom.hom Y.over
      simp only [Hom.smul_def, Mod.scalarRestriction_smul]
      rw [hγ]
      simp only [← Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft,
        MonoidalCategory.selfLeftAction_actionHomLeft, lift_whiskerRight, lift_whiskerLeft]
      congr 1
    have hkeyeq : (qπ ≫ gT) ≫ φ =
        y ≫ (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) := by
      have hterm : qπ ≫ SemiCartesianMonoidalCategory.toUnit U =
          y ≫ SemiCartesianMonoidalCategory.toUnit Y.over := by
        apply Over.OverMorphism.ext
        simp [qπ, y, SemiCartesianMonoidalCategory.toUnit, Limits.pullback.condition]
      calc (qπ ≫ gT) ≫ φ
          = (qπ ≫ SemiCartesianMonoidalCategory.toUnit U) ≫ (s ≫ φ) := by
            rw [hgTdef]; simp only [Category.assoc]
        _ = (y ≫ SemiCartesianMonoidalCategory.toUnit Y.over) ≫ t := by
            rw [hterm, hs]
        _ = y ≫ (SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) := by
            rw [Category.assoc]
    have hkey : ((qπ ≫ gT) • y) =
        y ≫ ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)) := by
      rw [hconv, ModObj.comp_smul, Category.comp_id]
      exact congrArg (fun k => k • y) hkeyeq
    have hfstact : Limits.pullback.fst Y.structureMap U.hom ≫
        ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left =
        ((qπ ≫ gT) • y).left := congrArg Over.Hom.left hkey.symm
    calc (degreeEvaluationOver Y 3 0 U 0 ξ).left ≫
          ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
        = ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map ≫
            Limits.pullback.fst Y.structureMap U.hom ≫
            ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left := by
          rw [hmark]; simp only [Category.assoc]
      _ = ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map ≫ ((qπ ≫ gT) • y).left := by
          simp only [Category.assoc]; rw [hfstact]
      _ = ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map ≫
            ((TargetPresheafAction.ofModObj (T) Y.over).act U gT).hom ≫
            Limits.pullback.fst Y.structureMap U.hom := by
          simp only [Category.assoc]; rw [hfst]
      _ = ξ.obj.of.obj.curve.marking 0 ≫ ξ.obj.of.obj.map ≫
            Limits.pullback.fst Y.structureMap U.hom := by
          simp only [← Category.assoc]; rw [← hmf]
      _ = (degreeEvaluationOver Y 3 0 U 0 ξ).left := hmark.symm
  dsimp only
  rw [hj]
  exact hfin

end HodgeAtoms
