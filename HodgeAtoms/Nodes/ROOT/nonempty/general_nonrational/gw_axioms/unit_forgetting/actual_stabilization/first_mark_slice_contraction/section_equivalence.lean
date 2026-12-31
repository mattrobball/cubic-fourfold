module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.first_mark_slice_contraction.curve_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_normalization_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace.isDomain_stalk_of_smooth
import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property.api
import StacksFrontier.AlgebraicGeometry.GlueingNearClosedPoints.EquivalenceSinglePoint

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

set_option backward.isDefEq.respectTransparency false in
/-- For a section `σ` of a projection `π`, whiskering a comparison over `π` by `σ` and
using `σ ≫ π = 𝟙` gives a comparison over the section composite, with the stated
component formula. -/
private theorem firstMarkSliceSectionComparison
    {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G H J : B ⥤ᵖ Cat.{v, u}}
    {σ : F ⟶ G} {π : G ⟶ F} {ρ : G ⟶ H} {π' : H ⟶ J} {Q : F ⟶ J}
    (θρ : ρ ≫ π' ≅ π ≫ Q) (hσ : σ ≫ π = 𝟙 F) :
    ∃ θe : (σ ≫ ρ) ≫ π' ≅ Q, ∀ (t : B) (η : F.obj t),
      (θe.hom.as.app t).toNatTrans.app η =
        (π'.app t).toFunctor.map (𝟙 ((σ ≫ ρ).app t).toFunctor.obj η) ≫
          (θρ.hom.as.app t).toNatTrans.app ((σ.app t).toFunctor.obj η) ≫
          (Q.app t).toFunctor.map
            (eqToHom (congrArg (fun m : F ⟶ F => (m.app t).toFunctor.obj η) hσ)) := by
  have hmap : ∀ (t : B) {a b : F.obj t} (hab : a = b),
      (Q.app t).toFunctor.map (eqToHom hab) =
        eqToHom (congrArg (Q.app t).toFunctor.obj hab) := by
    intro t a b hab
    cases hab
    simp
  refine ⟨(Bicategory.associator σ ρ π') ≪≫ (Bicategory.whiskerLeftIso σ θρ) ≪≫
    (Bicategory.associator σ π Q).symm ≪≫
    (Bicategory.whiskerRightIso (eqToIso hσ) Q) ≪≫ (Bicategory.leftUnitor Q), fun t η => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom]
  simp [hmap]
  exact congrArg (fun g => (θρ.hom.as.app t).toNatTrans.app ((σ.app t).toFunctor.obj η) ≫ g)
    (Category.comp_id (eqToHom (congrArg (fun m : F ⟶ F =>
      (Q.app t).toFunctor.obj ((m.app t).toFunctor.obj η)) hσ)))

set_option backward.isDefEq.respectTransparency false in
/-- For a comparison over the first marking with the stated component formula, the
transported section of its image agrees, under the comparison's curve map, with
the first marking followed by the contraction. -/
private theorem firstMarkSliceSectionEq
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n)
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (n - 1) β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y n β).fullsubcategory ⟶
      (degreeStableMapProperty Y (n - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (ρ : (universalCurveEvaluationsAndForgetting Y n β).1.1 ⟶
        ((universalCurveEvaluationsAndForgetting Y (n - 1) β).1).1)
    (θρ : ρ ≫ ((universalCurveEvaluationsAndForgetting Y (n - 1) β).1).2 ≅
        (universalCurveEvaluationsAndForgetting Y n β).1.2 ≫ liftStrongTrans.{1} qSlice)
    (hCurve : FirstMarkSliceCurveComparisonData Y β n hn qSlice rContraction ρ θρ) :
    let i₀ := Fin.cast (show n - 1 + 1 = n by omega) (0 : Fin (n - 1 + 1))
    let σ₀ := (universalCurveEvaluationsAndForgetting Y n β).2.2.1 i₀
    let MnLift := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    let Q := liftStrongTrans.{1} qSlice
    ∀ (e : MnLift ⟶ Un1.1) (θe : e ≫ Un1.2 ≅ Q) (μ : e ≅ σ₀ ≫ ρ)
      (hθe : ∀ (t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (η : MnLift.obj t),
        (θe.hom.as.app t).toNatTrans.app η =
          (Un1.2.app t).toFunctor.map ((μ.hom.as.app t).toNatTrans.app η) ≫
            (θρ.hom.as.app t).toNatTrans.app ((σ₀.app t).toFunctor.obj η) ≫
            (Q.app t).toFunctor.map
              (eqToHom (congrArg (fun m : MnLift ⟶ MnLift => (m.app t).toFunctor.obj η)
                (universalSections_comp_proj Y n β i₀))))
      (S : Over (Spec (.of ℂ))) (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op S⟩),
      let y := (e.app ⟨op S⟩).toFunctor.obj η
      let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
        CategoryTheory.yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
      let θeCurve : y.fst.obj.of.obj.curve.total ⟶
          ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
        ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
      secY ≫ θeCurve =
        η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
          rContraction S η := by
  intro i₀ σ₀ MnLift Un1 Q e θe μ hθe S η
  let t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := LocallyDiscrete.mk (op S)
  let x := (σ₀.app t).toFunctor.obj η
  have hθeS := hθe t η
  have hθeCurve :
      ((θe.hom.as.app t).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom =
        ((Un1.2.app t).toFunctor.map ((μ.hom.as.app t).toNatTrans.app η)).down.hom.iso.hom.hom.curve.hom ≫
          ((θρ.hom.as.app t).toNatTrans.app x).down.hom.iso.hom.hom.curve.hom ≫
          ((Q.app t).toFunctor.map
              (eqToHom (congrArg (fun m : MnLift ⟶ MnLift => (m.app t).toFunctor.obj η)
                (universalSections_comp_proj Y n β i₀)))).down.hom.iso.hom.hom.curve.hom := by
    rw [hθeS]
    rfl
  change
      CategoryTheory.yoneda.preimage
          (((e.app t).toFunctor.obj η).snd.val.section_.hom ≫
            ((e.app t).toFunctor.obj η).iso.inv.hom.iso.hom.1.left.hom) ≫
        ((θe.hom.as.app t).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom =
      η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
        rContraction S η
  rw [hθeCurve]
  let μMap := (Un1.2.app t).toFunctor.map ((μ.hom.as.app t).toNatTrans.app η)
  let θρMap := (θρ.hom.as.app t).toNatTrans.app x
  let QMap := (Q.app t).toFunctor.map
      (eqToHom (congrArg (fun m : MnLift ⟶ MnLift => (m.app t).toFunctor.obj η)
        (universalSections_comp_proj Y n β i₀)))
  let secY := CategoryTheory.yoneda.preimage
      (((e.app t).toFunctor.obj η).snd.val.section_.hom ≫
        ((e.app t).toFunctor.obj η).iso.inv.hom.iso.hom.1.left.hom)
  let yρ := ((σ₀ ≫ ρ).app t).toFunctor.obj η
  let secYρ : S.left ⟶ yρ.fst.obj.of.obj.curve.total :=
    CategoryTheory.yoneda.preimage (yρ.snd.val.section_.hom ≫ yρ.iso.inv.hom.iso.hom.1.left.hom)
  let secX : S.left ⟶ x.fst.obj.of.obj.curve.total :=
    CategoryTheory.yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
  have hsecρ : secYρ ≫ θρMap.down.hom.iso.hom.hom.curve.hom =
      secX ≫ rContraction S x.fst := hCurve.sections S x
  have hmark : secX = x.fst.obj.of.obj.curve.marking i₀ :=
    universalSections_extraSection_eq_marking Y n β i₀ S η
  have hsecμ : secY ≫ μMap.down.hom.iso.hom.hom.curve.hom = secYρ := by
    have hμMap : μMap = ((μ.hom.as.app t).toNatTrans.app η).fst := rfl
    rw [hμMap]
    exact (firstMarkSliceSectionTransport Y β (n - 1) S ((e.app t).toFunctor.obj η)).2
      ((μ.hom.as.app t).toNatTrans.app η)
  have hgen : ∀ (a b : MnLift.obj t) (hab : a = b),
      (a.obj.of.obj.curve.marking i₀ ≫ rContraction S a) ≫
          ((Q.app t).toFunctor.map (eqToHom hab)).down.hom.iso.hom.hom.curve.hom =
        b.obj.of.obj.curve.marking i₀ ≫ rContraction S b := by
    intro a b hab
    cases hab
    have hcurve :
        ((Q.app t).toFunctor.map (eqToHom (rfl : a = a))).down.hom.iso.hom.hom.curve.hom =
          𝟙 _ := by
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
      rfl
    rw [hcurve]
    exact Category.comp_id _
  have hQ :
      (x.fst.obj.of.obj.curve.marking i₀ ≫ rContraction S x.fst) ≫
          QMap.down.hom.iso.hom.hom.curve.hom =
        η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
          rContraction S η := by
    have hobj : (((universalCurveEvaluationsAndForgetting Y n β).1).2.app t).toFunctor.obj x = η :=
      congrArg (fun m : MnLift ⟶ MnLift => (m.app t).toFunctor.obj η)
        (universalSections_comp_proj Y n β i₀)
    exact hgen _ η hobj
  suffices hgoal :
      (secY ≫ μMap.down.hom.iso.hom.hom.curve.hom) ≫
          θρMap.down.hom.iso.hom.hom.curve.hom ≫ QMap.down.hom.iso.hom.hom.curve.hom =
        η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
          rContraction S η by
    exact (Category.assoc _ _ _).symm.trans hgoal
  rw [hsecμ]
  refine (Category.assoc secYρ θρMap.down.hom.iso.hom.hom.curve.hom
      QMap.down.hom.iso.hom.hom.curve.hom).symm.trans ?_
  rw [hsecρ, hmark]
  exact hQ

set_option backward.isDefEq.respectTransparency false in
/-- An arrow of the underlying stable maps of two objects of the tautological curve
carrying the transported section of the first to that of the second lifts uniquely
to an arrow of the tautological curve with that first component. -/
private theorem firstMarkSliceHomLift
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ)
    [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (S : Over (Spec (.of ℂ)))
    (x y : (universalCurveEvaluationsAndForgetting Y m β).1.1.obj ⟨op S⟩)
    (g : x.fst ⟶ y.fst)
    (hg : CategoryTheory.yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        g.down.hom.iso.hom.hom.curve.hom =
      CategoryTheory.yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)) :
    (∃ φ : x ⟶ y, φ.fst = g) ∧
      (∀ φ ψ : x ⟶ y, φ.fst = ψ.fst → φ = ψ) := by
  let T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := LocallyDiscrete.mk (op S)
  let U' := (universalCurveEvaluationsAndForgetting Y m β).1
  let q' := degreeForgetfulMorphism Y m β
  let π' := Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} m).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies m (Spec (.of ℂ)))
  have extU : ∀ {f₁ f₂ : x ⟶ y}, f₁.fst = f₂.fst → f₁ = f₂ := by
    intro f₁ f₂ h
    apply CategoricalPullback.hom_ext h
    have w : x.iso.hom ≫ (π'.app T).toFunctor.map f₁.snd =
        x.iso.hom ≫ (π'.app T).toFunctor.map f₂.snd := by
      rw [← f₁.w, ← f₂.w, h]
    have h' := (cancel_epi x.iso.hom).mp w
    apply ULift.ext
    apply Functor.Elements.hom_ext
    exact (ShrinkHoms.inverse ((markedCurveFamilies.{0} m).obj ⟨op S.left⟩)).map_injective h'
  let mm := x.iso.inv ≫ (q'.app T).toFunctor.map g ≫ y.iso.hom
  let Sh := ShrinkHoms.functor.{0} ((markedCurveFamilies.{0} m).obj ⟨op S.left⟩)
  refine ⟨⟨⟨g, ?_, ?_⟩, rfl⟩, fun φ ψ h => extU h⟩
  · refine ULiftHom.up.map ⟨Sh.map mm, ?_⟩
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    have hfam : (MarkedCurveSections.familyHom (Sh.map mm)).left.hom =
        x.iso.inv.hom.iso.hom.1.left.hom ≫
          yoneda.map g.down.hom.iso.hom.hom.curve.hom ≫
            y.iso.hom.hom.iso.hom.1.left.hom := by
      have h1 : (MarkedCurveSections.familyHom (Sh.map mm)).left.hom =
          (mm.hom.iso.hom).1.left.hom := by
        change ((ShrinkHoms.inverse ((markedCurveFamilies.{0} m).obj
          ⟨op S.left⟩)).map (Sh.map mm)).hom.iso.hom.1.left.hom = _
        rw [shrinkHoms_inverse_map_functor_map]
      have h2 : (mm.hom.iso.hom).1.left.hom =
          (x.iso.inv.hom.iso.hom ≫ ((q'.app T).toFunctor.map g).hom.iso.hom ≫
            y.iso.hom.hom.iso.hom).1.left.hom := rfl
      rw [h1, h2, MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.comp_left_hom]
      rfl
    have hZ : y.iso.inv.hom.iso.hom.1.left.hom ≫ y.iso.hom.hom.iso.hom.1.left.hom = 𝟙 _ := by
      have h := congrArg (fun k => k.hom.iso.hom.1.left.hom) y.iso.inv_hom_id
      have hc : (y.iso.inv ≫ y.iso.hom).hom.iso.hom.1.left.hom =
          (y.iso.inv.hom.iso.hom ≫ y.iso.hom.hom.iso.hom).1.left.hom := rfl
      rw [← MarkedCurveFamily.comp_left_hom, ← hc]
      exact h
    have hg' := congrArg CategoryTheory.yoneda.map hg
    simp only [CategoryTheory.yoneda.map_comp, CategoryTheory.yoneda.map_preimage] at hg'
    change x.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom (Sh.map mm)).left.hom =
      y.snd.val.section_.hom
    rw [hfam, ← Category.assoc, ← Category.assoc, hg', Category.assoc, hZ]
    erw [Category.comp_id]
  · change (q'.app T).toFunctor.map g ≫ y.iso.hom =
      x.iso.hom ≫ (ShrinkHoms.inverse ((markedCurveFamilies.{0} m).obj
        ⟨op S.left⟩)).map (Sh.map mm)
    rw [shrinkHoms_inverse_map_functor_map]
    simp only [mm, Iso.hom_inv_id_assoc]


set_option backward.isDefEq.respectTransparency false in
/-- The interior of every irreducible component of a prestable curve over an
algebraically closed field with vanishing first cohomology lies in the smooth
locus. -/
private theorem firstMarkSliceInteriorSubsetSmooth {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [PrestableFamily f] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) : interior E ⊆ f.smoothLocus := by
  have : AlgebraicGeometry.IsReduced X := isReduced_of_prestableFamily_field K f
  let i := X.irreducibleComponentι E hE
  let U : X.Opens := ⟨interior E, isOpen_interior⟩
  have hsurj : Surjective (pullback.snd i U.ι) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd,
      Stacks.AlgebraicGeometry.range_irreducibleComponentι]
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    have hy : U.ι y ∈ (U : Set X) := by
      rw [← Scheme.Opens.range_ι U]
      exact Set.mem_range_self y
    exact interior_subset (show U.ι y ∈ interior E from hy)
  haveI : IsIso (pullback.snd i U.ι) := isIso_of_isClosedImmersion_of_surjective _
  have hsm : Smooth (i ≫ f) := smooth_irreducibleComponent_of_prestable_genusZero K f hX hE
  have hU : Smooth (U.ι ≫ f) := by
    have h : U.ι = inv (pullback.snd i U.ι) ≫ pullback.fst i U.ι ≫ i := by
      rw [pullback.condition, IsIso.inv_hom_id_assoc]
    rw [h, Category.assoc, Category.assoc]
    infer_instance
  have hle := (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus f U).mp hU
  intro x hx
  exact hle hx

set_option backward.isDefEq.respectTransparency false in
/-- A smooth point of a scheme over a field lies on a unique irreducible
component. -/
private theorem firstMarkSliceEqOfMemOfSmooth {K : Type} [Field K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [LocallyOfFinitePresentation f]
    {E Z : Set X} {x : X} (hxsm : x ∈ f.smoothLocus)
    (hE : E ∈ irreducibleComponents X) (hZ : Z ∈ irreducibleComponents X)
    (hxE : x ∈ E) (hxZ : x ∈ Z) : E = Z := by
  let V := f.smoothLocus
  let y : V := ⟨x, hxsm⟩
  haveI : IsDomain (V.toScheme.presheaf.stalk y) :=
    isDomain_stalk_of_smooth (V.ι ≫ f) y
  have hVE : V.ι ⁻¹' E ∈ irreducibleComponents V.toScheme :=
    preimage_mem_irreducibleComponents hE V.ι.isOpenEmbedding ⟨x, hxE, y, rfl⟩
  have hVZ : V.ι ⁻¹' Z ∈ irreducibleComponents V.toScheme :=
    preimage_mem_irreducibleComponents hZ V.ι.isOpenEmbedding ⟨x, hxZ, y, rfl⟩
  have heqV : V.ι ⁻¹' E = V.ι ⁻¹' Z := by
    have h := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk y
      (Z₁ := ⟨V.ι ⁻¹' E, hVE⟩) (Z₂ := ⟨V.ι ⁻¹' Z, hVZ⟩) hxE hxZ
    exact congrArg Subtype.val h
  have hcap : E ∩ (V : Set X) = Z ∩ (V : Set X) := by
    ext z
    constructor
    · rintro ⟨hzE, hzV⟩
      have hz : (⟨z, hzV⟩ : V) ∈ V.ι ⁻¹' E := hzE
      rw [heqV] at hz
      exact ⟨hz, hzV⟩
    · rintro ⟨hzZ, hzV⟩
      have hz : (⟨z, hzV⟩ : V) ∈ V.ι ⁻¹' Z := hzZ
      rw [← heqV] at hz
      exact ⟨hz, hzV⟩
  have hcl : ∀ {W : Set X} (hW : W ∈ irreducibleComponents X) (hxW : x ∈ W),
      closure (W ∩ (V : Set X)) = W := by
    intro W hW hxW
    apply Set.Subset.antisymm
    · exact closure_minimal Set.inter_subset_left (isClosed_of_mem_irreducibleComponents W hW)
    · intro z hzW
      rw [mem_closure_iff]
      intro U hUopen hzU
      have h1 : (W ∩ U).Nonempty := ⟨z, hzW, hzU⟩
      have h2 : (W ∩ (V : Set X)).Nonempty := ⟨x, hxW, hxsm⟩
      obtain ⟨w, hwW, hwU, hwV⟩ := hW.1.isPreirreducible U (V : Set X) hUopen V.isOpen h1 h2
      exact ⟨w, hwU, hwW, hwV⟩
  rw [← hcl hE hxE, ← hcl hZ hxZ, hcap]

set_option backward.isDefEq.respectTransparency false in
/-- The special-point count of a component is the number of its special points. -/
private theorem firstMarkSliceSpecialPointCountEq {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    {C : PointedPrestableFamily (Spec (.of K)) n} [PrestableFamily C.toBase]
    [AlgebraicGeometry.IsNoetherian C.total]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.total.ringCatSheaf) 1))
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total) :
    specialPointCount C hE.1.genericPoint =
      {y : C.total | y ∈ E ∧ (y ∉ C.toBase.smoothLocus ∨
        ∃ i : Fin n, y ∈ Set.range (C.marking i))}.ncard := by
  obtain ⟨hinj, hrange⟩ := component_fromNormalization_injective_range K C.toBase hX hE
  unfold specialPointCount
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, hx⟩
    have hmem : (Scheme.Hom.fromNormalization
        (C.total.fromSpecResidueField hE.1.genericPoint)) x ∈
        Set.range (Scheme.Hom.fromNormalization
          (C.total.fromSpecResidueField hE.1.genericPoint)) := Set.mem_range_self x
    rwa [hrange] at hmem
  · rintro ⟨hyE, hy⟩
    rw [← hrange] at hyE
    obtain ⟨x, rfl⟩ := hyE
    exact ⟨x, hy, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- If a contraction over a field is an isomorphism and carries the forgotten
marking to the section and the remaining markings to the markings, then the
section point is smooth and unmarked. -/
private theorem firstMarkSliceSmoothUnmarkedOfIsIso {K : Type} [Field K] {m n : ℕ}
    {C' : PointedPrestableFamily (Spec (.of K)) m} {C : PointedPrestableFamily (Spec (.of K)) n}
    {r : C'.total ⟶ C.total} [IsIso r] (hrbase : r ≫ C.toBase = C'.toBase)
    {δ : Spec (.of K) ⟶ C.total} {forgotten : Fin m} {remaining : Fin n → Fin m}
    (hδ : C'.marking forgotten ≫ r = δ)
    (hrem : ∀ i : Fin n, C'.marking (remaining i) ≫ r = C.marking i)
    (hne : ∀ i : Fin n, remaining i ≠ forgotten)
    (hm0 : C'.marking forgotten (IsLocalRing.closedPoint K) ∈ C'.toBase.smoothLocus) :
    δ (IsLocalRing.closedPoint K) ∈ C.toBase.smoothLocus ∧
      ¬ ∃ i : Fin n, C.marking i (IsLocalRing.closedPoint K) = δ (IsLocalRing.closedPoint K) := by
  have hδpt : δ (IsLocalRing.closedPoint K) =
      r (C'.marking forgotten (IsLocalRing.closedPoint K)) := by
    rw [← hδ]
    exact Scheme.Hom.comp_apply _ _ _
  have hsmooth : C'.toBase.smoothLocus = r ⁻¹ᵁ C.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso (CategoryTheory.asIso r)
      (Iso.refl (Spec (.of K))) C'.toBase C.toBase (by simpa using hrbase)
    simpa using h
  have hsmooth_pt : δ (IsLocalRing.closedPoint K) ∈ C.toBase.smoothLocus := by
    have hmem : r (C'.marking forgotten (IsLocalRing.closedPoint K)) ∈
        C.toBase.smoothLocus := by
      have h2 : C'.marking forgotten (IsLocalRing.closedPoint K) ∈
          r ⁻¹ᵁ C.toBase.smoothLocus := by
        rw [← hsmooth]
        exact hm0
      exact h2
    rw [hδpt]
    exact hmem
  refine ⟨hsmooth_pt, ?_⟩
  rintro ⟨i, hi⟩
  have hrempt : C.marking i (IsLocalRing.closedPoint K) =
      r (C'.marking (remaining i) (IsLocalRing.closedPoint K)) := by
    have h := Scheme.Hom.comp_apply (C'.marking (remaining i)) r
      (IsLocalRing.closedPoint K)
    rw [hrem i] at h
    exact h
  have heq : C'.marking (remaining i) (IsLocalRing.closedPoint K) =
      C'.marking forgotten (IsLocalRing.closedPoint K) := by
    have hinj : Function.Injective r := by
      intro a b hab
      have h := congrArg (⇑(CategoryTheory.inv r)) hab
      simpa [← Scheme.Hom.comp_apply] using h
    apply hinj
    rw [← hrempt, hi, hδpt]
  exact C'.marking_apply_ne (hne i) _ heq

set_option backward.isDefEq.respectTransparency false in
/-- The base change of a contraction carries the pulled-back forgotten marking
to the pulled-back section and the pulled-back remaining markings to the
pulled-back markings. -/
private theorem firstMarkSlicePullbackMarkingComp {Sscr : Scheme.{0}} {m n : ℕ}
    (F' : PointedPrestableFamily Sscr m) (G' : PointedPrestableFamily Sscr n)
    {K : Type} [Field K] (t : Spec (.of K) ⟶ Sscr)
    {r : F'.total ⟶ G'.total} (hbase : r ≫ G'.toBase = F'.toBase)
    {δ : Sscr ⟶ G'.total} (hδ : δ ≫ G'.toBase = 𝟙 Sscr)
    {forgotten : Fin m} {remaining : Fin n → Fin m}
    (h0 : F'.marking forgotten ≫ r = δ)
    (hrem : ∀ i : Fin n, F'.marking (remaining i) ≫ r = G'.marking i) :
    (F'.pullback t).marking forgotten ≫
        pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hbase]) (by simp) =
      pullback.lift (t ≫ δ) (𝟙 _)
        (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ∧
    ∀ i : Fin n, (F'.pullback t).marking (remaining i) ≫
        pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hbase]) (by simp) =
      (G'.pullback t).marking i := by
  constructor
  · apply pullback.hom_ext
    · calc ((F'.pullback t).marking forgotten ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.fst G'.toBase t
          = (t ≫ F'.marking forgotten) ≫ r := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_fst]
        _ = t ≫ δ := congrArg (t ≫ ·) h0
        _ = pullback.lift (t ≫ δ) (𝟙 _)
              (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫
            pullback.fst G'.toBase t := (pullback.lift_fst _ _ _).symm
    · calc ((F'.pullback t).marking forgotten ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.snd G'.toBase t
          = 𝟙 (Spec (.of K)) := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_snd, Category.id_comp]
        _ = pullback.lift (t ≫ δ) (𝟙 _)
              (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫
            pullback.snd G'.toBase t := (pullback.lift_snd _ _ _).symm
  · intro i
    apply pullback.hom_ext
    · calc ((F'.pullback t).marking (remaining i) ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.fst G'.toBase t
          = (t ≫ F'.marking (remaining i)) ≫ r := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_fst]
        _ = t ≫ G'.marking i := congrArg (t ≫ ·) (hrem i)
        _ = (G'.pullback t).marking i ≫ pullback.fst G'.toBase t :=
            (PointedPrestableFamily.pullback_marking_fst G' t i).symm
    · calc ((F'.pullback t).marking (remaining i) ≫
            pullback.map F'.toBase t G'.toBase t r (𝟙 _) (𝟙 _)
              (by rw [Category.comp_id, hbase]) (by simp)) ≫
            pullback.snd G'.toBase t
          = 𝟙 (Spec (.of K)) := by
            rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_snd, ← Category.assoc,
              PointedPrestableFamily.pullback_marking_snd, Category.id_comp]
        _ = (G'.pullback t).marking i ≫ pullback.snd G'.toBase t :=
            (PointedPrestableFamily.pullback_marking_snd G' t i).symm

set_option backward.isDefEq.respectTransparency false in
/-- The extra-mark geometric fibre description for a single pair of stable
genus-zero families, with the section the image of the first marking, implies
the forgotten-mark fibre contraction predicate for the same morphism. -/
private theorem isForgotten_of_extraMarkFiberDescription
    {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ} (hn : 1 ≤ n)
    (F : PrestableMap q n) (G : PrestableMap q (n - 1))
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase)
    (hFstab : F.IsStableMap) (hGstab : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hExtra : extraMarkFiberDescription hn F G (Iso.refl _) r hbase δ hδ) :
    IsForgottenMarkFiberContraction F G
      (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) r hbase := by
  rw [HodgeAtoms.isForgottenMarkFiberContraction_iff]
  intro K _ _ t
  obtain ⟨-, hmapE, hmark0E, hmarksE, hgeoAll⟩ := (extraMarkFiberDescription_iff hn F G (Iso.refl _) r hbase δ hδ).mp hExtra
  let Ft := F.pullback t
  let Gt := G.pullback t
  let rt : Ft.curve.total ⟶ Gt.curve.total :=
    pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hbase]) (by simp)
  let δt : Spec (.of K) ⟶ Gt.curve.total :=
    pullback.lift (t ≫ δ) (𝟙 _) (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  let k := IsLocalRing.closedPoint K
  let p : Gt.curve.total := δt k
  have hgeo := hgeoAll K t
  obtain ⟨hrt0, hrtsucc⟩ := firstMarkSlicePullbackMarkingComp F.curve G.curve t hbase hδ hmark0E hmarksE
  have hrt0' : Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ rt = δt := hrt0
  have hrtsucc' : ∀ i : Fin (n - 1), Ft.curve.marking (Fin.cast (by omega) i.succ) ≫ rt =
      Gt.curve.marking i := hrtsucc
  have hrtmap : rt ≫ Gt.map = Ft.map := by
    have h1 : r ≫ G.map = F.map := by simpa using hmapE
    have hmapsnd : ∀ {V T : Scheme.{0}} {qq : V ⟶ S} {n : ℕ} (P : PrestableMap qq n)
        (t : T ⟶ S), (P.pullback t).map ≫ pullback.snd qq t =
        pullback.snd P.curve.toBase t :=
      fun P t => pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, PrestableMap.pullback_map_fst, ← Category.assoc,
        Stacks.CategoryTheory.Limits.pullback.map_fst, Category.assoc, h1,
        PrestableMap.pullback_map_fst]
    · rw [Category.assoc, hmapsnd, Stacks.CategoryTheory.Limits.pullback.map_snd, hmapsnd,
        Category.comp_id]
  have hXF : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Ft.curve.total.ringCatSheaf) 1) :=
    hF K t
  haveI : AlgebraicGeometry.IsNoetherian Ft.curve.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K Ft.curve.toBase
  have hm0smooth : Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k ∈
      Ft.curve.toBase.smoothLocus :=
    Ft.curve.range_marking_subset_smoothLocus _ ⟨k, rfl⟩
  have h0pt : rt (Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k) = p := by
    rw [← Scheme.Hom.comp_apply, hrt0']
  have hrtbase : rt ≫ Gt.curve.toBase = Ft.curve.toBase := by
    show rt ≫ (G.curve.pullback t).toBase = (F.curve.pullback t).toBase
    rw [PointedPrestableFamily.pullback_toBase, PointedPrestableFamily.pullback_toBase]
    exact Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _
  have hextra_iso : IsIso rt →
      p ∈ Gt.curve.toBase.smoothLocus ∧ ¬ ∃ i : Fin (n - 1), Gt.curve.marking i k = p := by
    intro hiso
    haveI := hiso
    exact firstMarkSliceSmoothUnmarkedOfIsIso hrtbase hrt0 hrtsucc (fun i => by simp) hm0smooth
  by_cases hcase : p ∈ Gt.curve.toBase.smoothLocus ∧
      ¬ ∃ i : Fin (n - 1), Gt.curve.marking i k = p
  · -- Isomorphism case: no exceptional component.
    haveI : IsIso rt := hgeo.isIso_of_smooth_unmarked ⟨hcase.1, hcase.2⟩
    have hnoexc : ¬ ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ⊆ E ∧
        specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3 := by
      rintro ⟨E, hE, hm, hc⟩
      have hEimp : E ∈ irreducibleComponents Ft.curve.total := hE.mem_irreducibleComponents
      have hspecE : {y : Ft.curve.total | y ∈ E ∧ (y ∉ Ft.curve.toBase.smoothLocus ∨
          ∃ i : Fin n, y ∈ Set.range (Ft.curve.marking i))}.ncard = 3 := by
        rw [← firstMarkSliceSpecialPointCountEq hXF hEimp]
        exact hc
      set E' := rt '' E with hE'def
      have hinj : Function.Injective rt := by
        intro a b hab
        have h := congrArg (⇑(CategoryTheory.inv rt)) hab
        simpa [← Scheme.Hom.comp_apply] using h
      have hinj' : Function.Injective (CategoryTheory.inv rt) := by
        intro a b hab
        have h := congrArg (⇑rt) hab
        simpa [← Scheme.Hom.comp_apply] using h
      have hE'imp : E' ∈ irreducibleComponents Gt.curve.total := by
        have h := Stacks.Homeomorph.image_mem_irreducibleComponents
          (Scheme.homeoOfIso (CategoryTheory.asIso rt)) hEimp
        simpa [Scheme.homeoOfIso_apply, hE'def] using h
      have hE'contr : Gt.IsContractedComponent E' := by
        refine (PrestableMap.isContractedComponent_iff Gt).2 ⟨hE'imp, ?_⟩
        have heq : Gt.map '' E' = Ft.map '' E := by
          have hfun : ⇑Gt.map ∘ ⇑rt = ⇑Ft.map := by
            funext y
            simp only [Function.comp_apply]
            rw [← Scheme.Hom.comp_apply, hrtmap]
          rw [hE'def, ← Set.image_comp, hfun]
        rw [heq]
        exact hE.subsingleton_image
      have hlowerG : 3 ≤ {y : Gt.curve.total | y ∈ E' ∧ (y ∉ Gt.curve.toBase.smoothLocus ∨
          ∃ i : Fin (n - 1), y ∈ Set.range (Gt.curve.marking i))}.ncard :=
        contractedComponent_fibre_specialPoint_ncard_ge_three G hG hGstab K t hE'contr
      have hsmooth : Ft.curve.toBase.smoothLocus = rt ⁻¹ᵁ Gt.curve.toBase.smoothLocus := by
        have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso (CategoryTheory.asIso rt)
          (Iso.refl (Spec (.of K))) Ft.curve.toBase Gt.curve.toBase (by simpa using hrtbase)
        simpa using h
      have hrtinv : ∀ z : Gt.curve.total, rt ((CategoryTheory.inv rt) z) = z := by
        intro z
        rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.inv_hom_id]
        rfl
      have hsub : insert (Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k)
          ((CategoryTheory.inv rt) '' {y : Gt.curve.total | y ∈ E' ∧
            (y ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y ∈ Set.range (Gt.curve.marking i))}) ⊆
          {y : Ft.curve.total | y ∈ E ∧ (y ∉ Ft.curve.toBase.smoothLocus ∨
            ∃ i : Fin n, y ∈ Set.range (Ft.curve.marking i))} := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨Set.singleton_subset_iff.mp hm,
            Or.inr ⟨Fin.cast (by omega) (0 : Fin (n - 1 + 1)), k, rfl⟩⟩
        · obtain ⟨z, hz, rfl⟩ := hy
          obtain ⟨hzE', hzspec⟩ := hz
          have hyE : (CategoryTheory.inv rt) z ∈ E := by
            obtain ⟨w, hwE, hw⟩ := hzE'
            have hww : w = (CategoryTheory.inv rt) z := hinj (by rw [hw, hrtinv])
            rwa [hww] at hwE
          refine ⟨hyE, ?_⟩
          rcases hzspec with hz | ⟨j, hj⟩
          · left
            intro hsm
            apply hz
            have hpre : rt ((CategoryTheory.inv rt) z) ∈ Gt.curve.toBase.smoothLocus := by
              have h2 : (CategoryTheory.inv rt) z ∈ rt ⁻¹ᵁ Gt.curve.toBase.smoothLocus := by
                rw [← hsmooth]
                exact hsm
              exact h2
            rwa [hrtinv] at hpre
          · right
            obtain ⟨w, hw⟩ := hj
            have hwk : w = k := Subsingleton.elim _ _
            subst hwk
            have hpt : rt (Ft.curve.marking (Fin.cast (by omega) j.succ) k) =
                rt ((CategoryTheory.inv rt) z) := by
              have h : rt (Ft.curve.marking (Fin.cast (by omega) j.succ) k) =
                  Gt.curve.marking j k := by
                rw [← Scheme.Hom.comp_apply, hrtsucc' j]
              rw [h, hw, hrtinv]
            have hzz : (CategoryTheory.inv rt) z =
                Ft.curve.marking (Fin.cast (by omega) j.succ) k := hinj hpt.symm
            exact ⟨Fin.cast (by omega) j.succ, by rw [hzz]; exact ⟨k, rfl⟩⟩
      have hm0not : Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k ∉
          (CategoryTheory.inv rt) '' {y : Gt.curve.total | y ∈ E' ∧
            (y ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y ∈ Set.range (Gt.curve.marking i))} := by
        rintro ⟨z, hz, hzz⟩
        obtain ⟨-, hzspec⟩ := hz
        have hz2 : z = p := by
          calc z = rt ((CategoryTheory.inv rt) z) := (hrtinv z).symm
            _ = rt (Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k) := congrArg _ hzz
            _ = p := h0pt
        obtain ⟨hsm, hun⟩ := hextra_iso inferInstance
        rcases hzspec with hz | ⟨j, hj⟩
        · rw [hz2] at hz
          exact hz hsm
        · obtain ⟨w, hw⟩ := hj
          have hwk : w = k := Subsingleton.elim _ _
          exact hun ⟨j, by rw [← hwk, hw, hz2]⟩
      have hfinE' : {y : Gt.curve.total | y ∈ E' ∧ (y ∉ Gt.curve.toBase.smoothLocus ∨
          ∃ i : Fin (n - 1), y ∈ Set.range (Gt.curve.marking i))}.Finite :=
        Set.finite_of_ncard_pos (by omega)
      have hcard : (insert (Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k)
          ((CategoryTheory.inv rt) '' {y : Gt.curve.total | y ∈ E' ∧
            (y ∉ Gt.curve.toBase.smoothLocus ∨
              ∃ i : Fin (n - 1), y ∈ Set.range (Gt.curve.marking i))})).ncard =
          {y : Gt.curve.total | y ∈ E' ∧ (y ∉ Gt.curve.toBase.smoothLocus ∨
            ∃ i : Fin (n - 1), y ∈ Set.range (Gt.curve.marking i))}.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem hm0not (Set.Finite.image _ hfinE'),
          Set.ncard_image_of_injective _ hinj']
      have hle := Set.ncard_le_ncard hsub (Set.finite_of_ncard_pos (by omega))
      rw [hcard, hspecE] at hle
      omega
    refine ⟨Or.inl inferInstance, ?_, ?_⟩
    · constructor
      · intro h
        exact absurd h (by simpa using hnoexc)
      · intro h
        exact absurd (inferInstance : IsIso rt) h
    · intro E hE hm hc
      exact absurd ⟨E, hE, hm, hc⟩ hnoexc
  · -- Exceptional case: the geometric component is contracted with three special points.
    have hcase' : p ∉ Gt.curve.toBase.smoothLocus ∨
        (∃ i : Fin (n - 1), Gt.curve.marking i k = p) := by
      by_contra hc
      apply hcase
      push_neg at hc
      exact ⟨hc.1, fun ⟨i, hi⟩ => hc.2 i hi⟩
    obtain ⟨Eex, hEex, hpclosed, hgeoE⟩ := hgeo.exceptional hcase'
    obtain ⟨-, hm0, hpre, hisoU, hmarksG, hattsNode, -⟩ := hgeoE
    have hEexContr : Ft.IsContractedComponent Eex := by
      refine (PrestableMap.isContractedComponent_iff Ft).2 ⟨hEex, ?_⟩
      have himg : rt '' Eex ⊆ {p} := by
        rintro y ⟨x, hx, rfl⟩
        rw [← hpre] at hx
        exact hx
      have hsub2 : Ft.map '' Eex ⊆ {Gt.map p} := by
        rintro y ⟨x, hx, rfl⟩
        have h1 : rt x = p := himg ⟨x, hx, rfl⟩
        have h2 : Ft.map x = Gt.map p := by
          rw [← hrtmap, Scheme.Hom.comp_apply, h1]
        rw [h2]
        exact Set.mem_singleton _
      exact Set.subsingleton_of_subset_singleton hsub2
    have hcount : specialPointCount Ft.curve
        hEexContr.mem_irreducibleComponents.1.genericPoint = 3 := by
      rw [firstMarkSliceSpecialPointCountEq hXF hEexContr.mem_irreducibleComponents]
      have hlower : 3 ≤ {y : Ft.curve.total | y ∈ Eex ∧
          (y ∉ Ft.curve.toBase.smoothLocus ∨
            ∃ i : Fin n, y ∈ Set.range (Ft.curve.marking i))}.ncard :=
        contractedComponent_fibre_specialPoint_ncard_ge_three F hF hFstab K t hEexContr
      have hupper : {y : Ft.curve.total | y ∈ Eex ∧
          (y ∉ Ft.curve.toBase.smoothLocus ∨
            ∃ i : Fin n, y ∈ Set.range (Ft.curve.marking i))}.ncard ≤ 3 := by
        let att : Set Ft.curve.total := Eex ∩ ⋃ Z : {Z : Set Ft.curve.total //
          Z ∈ irreducibleComponents Ft.curve.total ∧ Z ≠ Eex}, Z.1
        let succPts : Set Ft.curve.total := {y | ∃ j : Fin (n - 1),
          y = Ft.curve.marking (Fin.cast (by omega) j.succ) k ∧ y ∈ Eex}
        have hfin_cases : ∀ i : Fin n, i = Fin.cast (by omega) (0 : Fin (n - 1 + 1)) ∨
            ∃ j : Fin (n - 1), i = Fin.cast (by omega) j.succ := by
          intro i
          by_cases hi0 : i.val = 0
          · exact Or.inl (Fin.ext (by simp [hi0]))
          · refine Or.inr ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Fin.ext ?_⟩
            simp only [Fin.val_cast, Fin.val_succ]
            omega
        have hsub3 : {y : Ft.curve.total | y ∈ Eex ∧
            (y ∉ Ft.curve.toBase.smoothLocus ∨
              ∃ i : Fin n, y ∈ Set.range (Ft.curve.marking i))} ⊆
            {Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ∪ att ∪ succPts := by
          rintro y ⟨hyE, hy⟩
          rcases hy with hy | ⟨i, hi⟩
          · refine Or.inl (Or.inr ⟨hyE, ?_⟩)
            by_contra hyatt
            have hyU : y ∉ ⋃ Z : {Z : Set Ft.curve.total //
                Z ∈ irreducibleComponents Ft.curve.total ∧ Z ≠ Eex}, Z.1 := hyatt
            haveI : Finite {Z : Set Ft.curve.total //
                Z ∈ irreducibleComponents Ft.curve.total ∧ Z ≠ Eex} := by
              haveI : Finite (irreducibleComponents Ft.curve.total) :=
                AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian
              exact Finite.of_injective
                (fun Z => (⟨Z.1, Z.2.1⟩ : irreducibleComponents Ft.curve.total))
                (fun a b h => Subtype.ext (congrArg (fun Z : irreducibleComponents Ft.curve.total => (Z : Set Ft.curve.total)) h))
            have hUclosed : IsClosed (⋃ Z : {Z : Set Ft.curve.total //
                Z ∈ irreducibleComponents Ft.curve.total ∧ Z ≠ Eex}, Z.1) :=
              isClosed_iUnion_of_finite (fun Z => isClosed_of_mem_irreducibleComponents Z.1 Z.2.1)
            have hUE : (⋃ Z : {Z : Set Ft.curve.total //
                Z ∈ irreducibleComponents Ft.curve.total ∧ Z ≠ Eex}, Z.1)ᶜ ⊆ Eex := by
              intro z hz
              have hzcov : z ∈ ⋃₀ irreducibleComponents Ft.curve.total := by
                rw [sUnion_irreducibleComponents]
                exact Set.mem_univ z
              obtain ⟨W, hW, hzW⟩ := Set.mem_sUnion.mp hzcov
              by_cases hWE : W = Eex
              · rwa [hWE] at hzW
              · exact absurd (Set.mem_iUnion.mpr ⟨⟨W, hW, hWE⟩, hzW⟩) hz
            have hyint : y ∈ interior Eex :=
              interior_maximal hUE hUclosed.isOpen_compl hyU
            exact hy ((firstMarkSliceInteriorSubsetSmooth Ft.curve.toBase hXF hEex) hyint)
          · obtain ⟨z, hz⟩ := hi
            have hzk : z = k := Subsingleton.elim _ _
            subst hzk
            rcases hfin_cases i with rfl | ⟨j, rfl⟩
            · exact Or.inl (Or.inl (Set.mem_singleton_iff.mpr hz.symm))
            · exact Or.inr ⟨j, hz.symm, hyE⟩
        have hpt_of_mem : ∀ j : Fin (n - 1),
            Ft.curve.marking (Fin.cast (by omega) j.succ) k ∈ Eex →
            Gt.curve.marking j k = p := by
          intro j hjE
          have hpt : rt (Ft.curve.marking (Fin.cast (by omega) j.succ) k) =
              Gt.curve.marking j k := by
            have h : rt (Ft.curve.marking (Fin.cast (by omega) j.succ) k) =
                Gt.curve.marking j k := by
              rw [← Scheme.Hom.comp_apply, hrtsucc' j]
            exact h
          have h2 : rt (Ft.curve.marking (Fin.cast (by omega) j.succ) k) ∈ ({p} : Set _) := by
            have hmem : Ft.curve.marking (Fin.cast (by omega) j.succ) k ∈ rt ⁻¹' {p} := by
              rw [hpre]
              exact hjE
            exact hmem
          rw [hpt] at h2
          exact Set.mem_singleton_iff.mp h2
        by_cases hmarked : ∃ i : Fin (n - 1), Gt.curve.marking i k = p
        · obtain ⟨i0, hi0⟩ := hmarked
          have hatt1 : att.ncard = 1 := (hmarksG i0 hi0).2
          have hsuccsub : succPts ⊆
              {Ft.curve.marking (Fin.cast (by omega) i0.succ) k} := by
            rintro y ⟨j, rfl, hyE⟩
            have h1 : Gt.curve.marking j k = p := hpt_of_mem j hyE
            have hji : j = i0 := by
              by_contra hne
              exact Gt.curve.marking_apply_ne hne k (h1.trans hi0.symm)
            rw [hji]
            exact Set.mem_singleton _
          have hfinatt : att.Finite := Set.finite_of_ncard_pos (by omega)
          have hfinsucc : succPts.Finite :=
            (Set.finite_singleton _).subset hsuccsub
          have hSfin : ({Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ∪
              att ∪ succPts).Finite :=
            ((Set.finite_singleton _).union hfinatt).union hfinsucc
          have hsucc1 : succPts.ncard ≤ 1 := by
            rw [← Set.ncard_singleton (Ft.curve.marking (Fin.cast (by omega) i0.succ) k)]
            exact Set.ncard_le_ncard hsuccsub (Set.finite_singleton _)
          have hunion := Set.ncard_union_le
            ({Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ∪ att) succPts
          have hunion2 := Set.ncard_union_le
            {Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} att
          rw [Set.ncard_singleton, hatt1] at hunion2
          have hle := Set.ncard_le_ncard hsub3 hSfin
          omega
        · have hns : p ∉ Gt.curve.toBase.smoothLocus := by
            rcases hcase' with h | h
            · exact h
            · exact absurd h hmarked
          have hatt2 : att.ncard = 2 := hattsNode hns
          have hsuccempty : succPts = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            rintro y ⟨j, rfl, hyE⟩
            have h1 : Gt.curve.marking j k = p := hpt_of_mem j hyE
            have hsm : Gt.curve.marking j k ∈ Gt.curve.toBase.smoothLocus :=
              Gt.curve.range_marking_subset_smoothLocus _ ⟨k, rfl⟩
            rw [h1] at hsm
            exact hns hsm
          have hfinatt : att.Finite := Set.finite_of_ncard_pos (by omega)
          have hSfin : ({Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ∪
              att ∪ succPts).Finite := by
            rw [hsuccempty]
            exact ((Set.finite_singleton _).union hfinatt).union (Set.finite_empty)
          have hunion := Set.ncard_union_le
            ({Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ∪ att) succPts
          have hunion2 := Set.ncard_union_le
            {Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} att
          rw [Set.ncard_singleton, hatt2] at hunion2
          rw [hsuccempty, Set.ncard_empty] at hunion
          have hle := Set.ncard_le_ncard hsub3 hSfin
          rw [hsuccempty] at hle
          omega
      exact le_antisymm hupper hlower
    have hexc : ∃ (E : Set Ft.curve.total) (hE : Ft.IsContractedComponent E),
        {Ft.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) k} ⊆ E ∧
        specialPointCount Ft.curve hE.mem_irreducibleComponents.1.genericPoint = 3 :=
      ⟨Eex, hEexContr, Set.singleton_subset_iff.mpr hm0, hcount⟩
    refine ⟨Or.inr hexc, ?_, ?_⟩
    · constructor
      · intro _
        intro hiso
        exact hcase (hextra_iso hiso)
      · intro _
        exact hexc
    · intro E hE hm hc
      have hEE : E = Eex := firstMarkSliceEqOfMemOfSmooth Ft.curve.toBase hm0smooth hE.mem_irreducibleComponents
        hEexContr.mem_irreducibleComponents
        (Set.singleton_subset_iff.mp hm) hm0
      subst hEE
      refine ⟨p, hpclosed, hpre, ?_, hisoU⟩
      have himg : rt '' E ⊆ {p} := by
        rintro y ⟨x, hx, rfl⟩
        rw [← hpre] at hx
        exact hx
      exact Set.subsingleton_of_subset_singleton himg


set_option backward.isDefEq.respectTransparency false in
/-- The fixed-base functor from stable maps to structured arrows given by the
first-mark contraction: an object maps to its image under the slice functor
with the section given by the contracted first marking. -/
private noncomputable def firstMarkSliceSectionFunctor
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ)
    [(degreeStableMapProperty Y (m + 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (m + 1 - 1) β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y (m + 1) β).fullsubcategory ⟶
      (degreeStableMapProperty Y (m + 1 - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (m + 1) β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β (m + 1) (by omega)
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (S : Over (Spec (.of ℂ))) :
    ((degreeStableMapProperty Y (m + 1) β).prop (LocallyDiscrete.mk (op S))).FullSubcategory ⥤
      StructuredArrow (Over.mk (𝟙 S.left))
        ((ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
          PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver) :
          ((degreeStableMapProperty Y (m + 1 - 1) β).prop
            (LocallyDiscrete.mk (op S))).FullSubcategory ⥤ Over S.left) where
  obj η := StructuredArrow.mk (Over.homMk (η.obj.of.obj.curve.marking
      (Fin.cast (by omega) (0 : Fin (m + 1 - 1 + 1))) ≫ rContraction S η) (by
    obtain ⟨hbase, -, -⟩ := hFibers.fiber S η
    show (η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (m + 1 - 1 + 1))) ≫
        rContraction S η) ≫
      ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.toBase = 𝟙 S.left
    rw [Category.assoc, hbase, η.obj.of.obj.curve.marking_comp_toBase]))
  map {η η'} φ := StructuredArrow.homMk ((qSlice.app ⟨op S⟩).toFunctor.map φ) (by
    ext1
    show (η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (m + 1 - 1 + 1))) ≫
        rContraction S η) ≫
      ((qSlice.app ⟨op S⟩).toFunctor.map φ).hom.iso.hom.hom.curve.hom =
      η'.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (m + 1 - 1 + 1))) ≫
        rContraction S η'
    rw [Category.assoc, hFibers.naturality S φ, ← Category.assoc]
    congr 1
    exact φ.hom.iso.hom.hom.curve.marking_comp_hom _)
  map_id := by
    intro η
    apply StructuredArrow.hom_ext
    show (qSlice.app ⟨op S⟩).toFunctor.map (𝟙 η) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  map_comp := by
    intro η η' η'' φ ψ
    apply StructuredArrow.hom_ext
    show (qSlice.app ⟨op S⟩).toFunctor.map (φ ≫ ψ) =
      (qSlice.app ⟨op S⟩).toFunctor.map φ ≫ (qSlice.app ⟨op S⟩).toFunctor.map ψ
    exact CategoryTheory.Functor.map_comp _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The contraction as a natural transformation from the curve functor to the
section functor composed with the curve functor. -/
private noncomputable def firstMarkSliceSectionNatTrans
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ)
    [(degreeStableMapProperty Y (m + 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (m + 1 - 1) β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y (m + 1) β).fullsubcategory ⟶
      (degreeStableMapProperty Y (m + 1 - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (m + 1) β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β (m + 1) (by omega)
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (S : Over (Spec (.of ℂ))) :
    ((ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver) :
        ((degreeStableMapProperty Y (m + 1) β).prop
          (LocallyDiscrete.mk (op S))).FullSubcategory ⥤ Over S.left) ⟶
      firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S ⋙
        StructuredArrow.proj _ _ ⋙
        ((ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
          PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver) :
          ((degreeStableMapProperty Y (m + 1 - 1) β).prop
            (LocallyDiscrete.mk (op S))).FullSubcategory ⥤ Over S.left) where
  app η := Over.homMk (rContraction S η) (by
    obtain ⟨hbase, -, -⟩ := hFibers.fiber S η
    exact hbase)
  naturality := by
    intro η η' φ
    ext1
    show φ.hom.iso.hom.hom.curve.hom ≫ rContraction S η' =
      rContraction S η ≫
        ((qSlice.app ⟨op S⟩).toFunctor.map φ).hom.iso.hom.hom.curve.hom
    exact (hFibers.naturality S φ).symm

set_option backward.isDefEq.respectTransparency false in
/-- The functor from the tautological curve to structured arrows sending an
object to its underlying stable map with its transported section. -/
private noncomputable def firstMarkSliceSectionDownFunctor
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ)
    [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (S : Over (Spec (.of ℂ))) :
    ↥(((universalCurveEvaluationsAndForgetting Y m β).1.1).obj ⟨op S⟩) ⥤
      StructuredArrow (Over.mk (𝟙 S.left))
        ((ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
          PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver) :
          ((degreeStableMapProperty Y m β).prop
            (LocallyDiscrete.mk (op S))).FullSubcategory ⥤ Over S.left) where
  obj x := StructuredArrow.mk (Over.homMk
    (CategoryTheory.yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom))
    ((firstMarkSliceSectionTransport Y β m S x).1))
  map {x y} φ := StructuredArrow.homMk φ.fst.down (by
    ext1
    show CategoryTheory.yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.fst.down.hom.iso.hom.hom.curve.hom =
      CategoryTheory.yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
    exact (firstMarkSliceSectionTransport Y β m S x).2 φ)
  map_id := by
    intro x
    apply StructuredArrow.hom_ext
    show (CategoryTheory.Limits.CategoricalPullback.Hom.fst (𝟙 x)).down = _
    rw [CategoricalPullback.id_fst]
    rfl
  map_comp := by
    intro x y z φ ψ
    apply StructuredArrow.hom_ext
    show (CategoryTheory.Limits.CategoricalPullback.Hom.fst (φ ≫ ψ)).down = _
    rw [CategoricalPullback.comp_fst]
    rfl


set_option backward.isDefEq.respectTransparency false in
/-- The section of an object of the downward tautological-curve functor is its
transported section. -/
private theorem firstMarkSliceSectionDownFunctor_obj_hom_left
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ) [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (S : Over (Spec (.of ℂ)))
    (x : ↥(((universalCurveEvaluationsAndForgetting Y m β).1.1).obj ⟨op S⟩)) :
    ((firstMarkSliceSectionDownFunctor Y β m S).obj x).hom.left =
      CategoryTheory.yoneda.preimage
        (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The first component of a morphism in the downward tautological-curve
functor is the lowered first component. -/
private theorem firstMarkSliceSectionDownFunctor_map_right
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ) [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (S : Over (Spec (.of ℂ)))
    {x y : ↥(((universalCurveEvaluationsAndForgetting Y m β).1.1).obj ⟨op S⟩)}
    (φ : x ⟶ y) :
    ((firstMarkSliceSectionDownFunctor Y β m S).map φ).right = φ.fst.down := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying morphism of the curve functor applied to a stable-map
morphism is its curve map. -/
private theorem firstMarkSliceCurveMapLeft
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ) [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (S : Over (Spec (.of ℂ)))
    {x y : ((degreeStableMapProperty Y m β).prop
      (LocallyDiscrete.mk (op S))).FullSubcategory}
    (g : x ⟶ y) :
    (((ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver).map g).left) =
      g.hom.iso.hom.hom.curve.hom := rfl


set_option backward.isDefEq.respectTransparency false in

set_option backward.isDefEq.respectTransparency false in
/-- The section functor built from the first-mark contraction is an equivalence
at every base, by the forgotten-mark fibre contraction equivalence. -/
private theorem firstMarkSliceSectionFunctor_isEquivalence
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ) (hn : 1 ≤ m + 1) (hβn : β ≠ 0 ∨ 4 ≤ m + 1)
    [(degreeStableMapProperty Y (m + 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (m + 1 - 1) β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y (m + 1) β).fullsubcategory ⟶
      (degreeStableMapProperty Y (m + 1 - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (m + 1) β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β (m + 1) hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (S : Over (Spec (.of ℂ))) :
    (firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S).IsEquivalence := by
    have hcondall : ∀ (S : Over (Spec (.of ℂ)))
        (η : ((degreeStableMapProperty Y (m + 1) β).prop
          (LocallyDiscrete.mk (op S))).FullSubcategory),
        let ξδ := (firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S).obj η
        let G := ξδ.right.obj.of.obj
        let F := η.obj.of.obj
        let r : F.curve.total ⟶ G.curve.total :=
          ((firstMarkSliceSectionNatTrans Y β m qSlice rContraction hFibers S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        IsForgottenMarkFiberContraction F G 0 r
          (Over.w ((firstMarkSliceSectionNatTrans Y β m qSlice rContraction
            hFibers S).app η)) ∧
        r ≫ G.map = F.map ∧
        (∀ i : Fin m, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r := by
      intro S η
      obtain ⟨hbase, hmap, hmarks, hextra⟩ := hFibers.fiber S η
      refine ⟨?_, hmap, hmarks, rfl⟩
      exact isForgotten_of_extraMarkFiberDescription (by omega)
        η.obj.of.obj ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj
        η.obj.of.property ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.property
        (stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable η.property))
        (stableMapObjectProperty_prop_iff.mp
          (degreeStableMapProperty_stable ((qSlice.app ⟨op S⟩).toFunctor.obj η).property))
        (rContraction S η) hbase _ (by
          rw [Category.assoc, hbase, η.obj.of.obj.curve.marking_comp_toBase]) hextra
    exact qstab2SectionInverse Y β m (by
      rcases hβn with h | h
      · exact Or.inl h
      · exact Or.inr (by omega))
      (fun S => firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S)
      (fun S => firstMarkSliceSectionNatTrans Y β m qSlice rContraction hFibers S)
      (fun S => hcondall S) S

set_option backward.isDefEq.respectTransparency false in
/-- The downward functor from the tautological curve to structured arrows is
full: a stable-map arrow carrying the transported section lifts. -/
private theorem firstMarkSliceSectionDownFunctor_full
(Y : SmoothProjectiveComplexVariety)
(β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
(m : ℕ) [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
(S : Over (Spec (.of ℂ))) :
(firstMarkSliceSectionDownFunctor Y β m S).Full := by
  refine ⟨?_⟩
  intro x y f
  have hsecf : CategoryTheory.yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        f.right.hom.iso.hom.hom.curve.hom =
      CategoryTheory.yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) := by
    have h := congrArg (fun a => a.left) f.w
    simp only [Over.comp_left, firstMarkSliceSectionDownFunctor_obj_hom_left,
      firstMarkSliceCurveMapLeft] at h
    exact h
  exact (firstMarkSliceHomLift Y β m S x y
      (ULiftHom.up.map f.right : x.fst ⟶ y.fst) hsecf).1.elim
    (fun φ hφfst => ⟨φ, by
      apply StructuredArrow.hom_ext
      show φ.fst.down = f.right
      exact (congrArg ULift.down hφfst).trans (ULiftHom.up_map_down.{0, 1, 1} f.right)⟩)
set_option backward.isDefEq.respectTransparency false in
/-- The downward functor from the tautological curve to structured arrows is
faithful: a tautological arrow is determined by its first component. -/
private theorem firstMarkSliceSectionDownFunctor_faithful
(Y : SmoothProjectiveComplexVariety)
(β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
(m : ℕ) [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
(S : Over (Spec (.of ℂ))) :
(firstMarkSliceSectionDownFunctor Y β m S).Faithful := by
  refine ⟨?_⟩
  intro x y φ ψ h
  have hright : φ.fst.down = ψ.fst.down := by
    have h2 := congrArg StructuredArrow.Hom.right h
    rwa [firstMarkSliceSectionDownFunctor_map_right,
      firstMarkSliceSectionDownFunctor_map_right] at h2
  have hfst : φ.fst = ψ.fst := ULift.ext hright
  exact (firstMarkSliceHomLift Y β m S x y φ.fst
    ((firstMarkSliceSectionTransport Y β m S x).2 φ)).2 φ ψ hfst

set_option backward.isDefEq.respectTransparency false in
/-- The composite of the first-mark functor with the downward functor is
naturally isomorphic to the universe-lift downward functor followed by the
section functor, via the components of the comparison for the first marking. -/
private noncomputable def firstMarkSliceFibreIso
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ) (hn : 1 ≤ m + 1)
    [(degreeStableMapProperty Y (m + 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (m + 1 - 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y (m + 1) β).fullsubcategory ⟶
      (degreeStableMapProperty Y (m + 1 - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (m + 1) β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β (m + 1) hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (ρ : (universalCurveEvaluationsAndForgetting Y (m + 1) β).1.1 ⟶
        ((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).1)
    (θρ : ρ ≫ ((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).2 ≅
        (universalCurveEvaluationsAndForgetting Y (m + 1) β).1.2 ≫ liftStrongTrans.{1} qSlice)
    (hCurve : FirstMarkSliceCurveComparisonData Y β (m + 1) hn qSlice rContraction ρ θρ)
    (θe : ((universalSections Y (m + 1) β (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ) ≫
        ((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).2 ≅
      liftStrongTrans.{1} qSlice)
    (hθecomp : ∀ (t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      (η : ((degreeStableMapProperty Y (m + 1) β).fullsubcategory.comp catULift.{1}).obj t),
      (θe.hom.as.app t).toNatTrans.app η =
        (((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).2.app t).toFunctor.map
            (𝟙 (((universalSections Y (m + 1) β (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ).app t).toFunctor.obj η) ≫
          (θρ.hom.as.app t).toNatTrans.app
            ((((universalCurveEvaluationsAndForgetting Y (m + 1) β).2.2.1
              (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))).app t).toFunctor.obj η) ≫
          ((liftStrongTrans.{1} qSlice).app t).toFunctor.map
            (eqToHom (congrArg
              (fun mm : ((degreeStableMapProperty Y (m + 1) β).fullsubcategory.comp catULift.{1}) ⟶
                ((degreeStableMapProperty Y (m + 1) β).fullsubcategory.comp catULift.{1}) =>
                (mm.app t).toFunctor.obj η)
              (universalSections_comp_proj Y (m + 1) β
                (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1))))))) :
    ∀ S : Over (Spec (.of ℂ)),
      ((((universalSections Y (m + 1) β (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ).app ⟨op S⟩).toFunctor ⋙ firstMarkSliceSectionDownFunctor Y β m S) ≅
        (ULiftHom.down (C := ((degreeStableMapProperty Y (m + 1) β).prop
            (LocallyDiscrete.mk (op S))).FullSubcategory) ⋙
          firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S) := by
  intro S
  let Φ := firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S
  let D := firstMarkSliceSectionDownFunctor Y β m S
  refine NatIso.ofComponents (fun η => StructuredArrow.isoMk
      { hom := ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down
        inv := ((θe.inv.as.app ⟨op S⟩).toNatTrans.app η).down
        hom_inv_id := by
          have h := congrArg (fun μ => (μ.as.app ⟨op S⟩).toNatTrans.app η) θe.hom_inv_id
          simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at h
          have h2 := congrArg ULiftHom.down.map h
          simp only [Functor.map_comp, Functor.map_id, ULiftHom.down_map] at h2
          exact h2
        inv_hom_id := by
          have h := congrArg (fun μ => (μ.as.app ⟨op S⟩).toNatTrans.app η) θe.inv_hom_id
          simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at h
          have h2 := congrArg ULiftHom.down.map h
          simp only [Functor.map_comp, Functor.map_id, ULiftHom.down_map] at h2
          exact h2 } ?_) ?_
  · have hsecη := firstMarkSliceSectionEq Y β (m + 1) hn qSlice rContraction ρ θρ hCurve
      _ θe (Iso.refl _) (fun t η => hθecomp t η) S η
    ext1
    rw [Over.comp_left, firstMarkSliceCurveMapLeft]
    exact hsecη
  · intro η η' φ
    apply StructuredArrow.hom_ext
    exact congrArg ULift.down ((θe.hom.as.app ⟨op S⟩).toNatTrans.naturality φ)
/-- The first-mark functor at a fixed base is an equivalence: it is identified,
through the downward functor from the tautological curve, with the section
functor provided by the forgotten-mark contraction equivalence. -/
private theorem firstMarkSliceFibreEquivalence
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (m : ℕ) (hn : 1 ≤ m + 1) (hβn : β ≠ 0 ∨ 4 ≤ m + 1)
    [(degreeStableMapProperty Y (m + 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y (m + 1 - 1) β).IsClosedUnderMapObj]
    [(degreeStableMapProperty Y m β).IsClosedUnderMapObj]
    (qSlice : (degreeStableMapProperty Y (m + 1) β).fullsubcategory ⟶
      (degreeStableMapProperty Y (m + 1 - 1) β).fullsubcategory)
    (rContraction : ∀ (S : Over (Spec (.of ℂ)))
      (η : (degreeStableMapProperty Y (m + 1) β).fullsubcategory.obj ⟨op S⟩),
      η.obj.of.obj.curve.total ⟶
        ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
    (hFibers : FirstMarkSliceQSliceFibers Y β (m + 1) hn
      (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
    (ρ : (universalCurveEvaluationsAndForgetting Y (m + 1) β).1.1 ⟶
        ((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).1)
    (θρ : ρ ≫ ((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).2 ≅
        (universalCurveEvaluationsAndForgetting Y (m + 1) β).1.2 ≫ liftStrongTrans.{1} qSlice)
    (hCurve : FirstMarkSliceCurveComparisonData Y β (m + 1) hn qSlice rContraction ρ θρ)
    (θe : ((universalSections Y (m + 1) β
        (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ) ≫
        ((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).2 ≅
      liftStrongTrans.{1} qSlice)
    (hθecomp : ∀ (t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
      (η : ((degreeStableMapProperty Y (m + 1) β).fullsubcategory.comp catULift.{1}).obj t),
      (θe.hom.as.app t).toNatTrans.app η =
        (((universalCurveEvaluationsAndForgetting Y (m + 1 - 1) β).1).2.app t).toFunctor.map
            (𝟙 (((universalSections Y (m + 1) β
              (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ).app t).toFunctor.obj η) ≫
          (θρ.hom.as.app t).toNatTrans.app
            (((universalSections Y (m + 1) β
              (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))).app t).toFunctor.obj η) ≫
          ((liftStrongTrans.{1} qSlice).app t).toFunctor.map
            (eqToHom (congrArg
              (fun mm : ((degreeStableMapProperty Y (m + 1) β).fullsubcategory.comp catULift.{1}) ⟶
                ((degreeStableMapProperty Y (m + 1) β).fullsubcategory.comp catULift.{1}) =>
                (mm.app t).toFunctor.obj η)
              (universalSections_comp_proj Y (m + 1) β
                (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1))))))) :
    ∀ S : Over (Spec (.of ℂ)),
      ((((universalSections Y (m + 1) β
        (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ).app ⟨op S⟩).toFunctor).IsEquivalence := by
  intro S
  haveI : (firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S).IsEquivalence :=
    firstMarkSliceSectionFunctor_isEquivalence Y β m hn hβn qSlice rContraction hFibers S
  haveI : (firstMarkSliceSectionDownFunctor Y β m S).Full :=
    firstMarkSliceSectionDownFunctor_full Y β m S
  haveI : (firstMarkSliceSectionDownFunctor Y β m S).Faithful :=
    firstMarkSliceSectionDownFunctor_faithful Y β m S
  haveI : ((((universalSections Y (m + 1) β
        (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ).app ⟨op S⟩).toFunctor ⋙
      firstMarkSliceSectionDownFunctor Y β m S).IsEquivalence :=
    (((ULiftHom.equiv (C := ((degreeStableMapProperty Y (m + 1) β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory)).symm.trans
      (firstMarkSliceSectionFunctor Y β m qSlice rContraction hFibers S).asEquivalence).changeFunctor
        (firstMarkSliceFibreIso Y β m hn qSlice rContraction hFibers
          ρ θρ hCurve θe hθecomp S).symm).isEquivalence_functor
  exact Stacks.AlgebraicGeometry.isEquivalence_of_comp_fullyFaithful
    (((universalSections Y (m + 1) β
      (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1)))) ≫ ρ).app
        ⟨op S⟩).toFunctor
    (firstMarkSliceSectionDownFunctor Y β m S)
/-- The first-marked point functor over the stabilized slice, with its equivalence and
comparison of the universal section. -/
@[blueprint "first_mark_slice_contraction.section_equivalence"]
theorem firstMarkSliceSectionEquivalence
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n - 1) β
    let B := Over (Spec (.of ℂ))
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n - 1) β).fullsubcategory
    let MnLift := Mn.comp catULift.{1}
    let Un := (universalCurveEvaluationsAndForgetting Y n β).1
    let Un1 := (universalCurveEvaluationsAndForgetting Y (n - 1) β).1
    let i₀ := Fin.cast (show n - 1 + 1 = n by omega) (0 : Fin (n - 1 + 1))
    let σ₀ := (universalCurveEvaluationsAndForgetting Y n β).2.2.1 i₀
    ∀ (qSlice : Mn ⟶ Mn1)
      (rContraction : ∀ (S : B) (η : Mn.obj ⟨op S⟩),
        η.obj.of.obj.curve.total ⟶
          ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total)
      (hFibers : FirstMarkSliceQSliceFibers Y β n hn
        (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction)
      (hBaseChange : FirstMarkSliceQSliceBaseChange Y β n hn
        (fun S => (qSlice.app ⟨op S⟩).toFunctor) rContraction hFibers
        (fun _ _ a => Cat.Hom.toNatIso (qSlice.naturality a.op.toLoc)))
      (ρ : Un.1 ⟶ Un1.1)
      (θρ : ρ ≫ Un1.2 ≅ Un.2 ≫ liftStrongTrans.{1} qSlice)
      (hCurve : FirstMarkSliceCurveComparisonData Y β n hn qSlice rContraction ρ θρ),
      let Q := liftStrongTrans.{1} qSlice
      ∃ (e : MnLift ⟶ Un1.1)
        (θe : e ≫ Un1.2 ≅ Q),
        (∀ S : B, (e.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
        (∃ μ : e ≅ σ₀ ≫ ρ, ∀ (S : B) (η : MnLift.obj ⟨op S⟩),
          let t := LocallyDiscrete.mk (op S)
          let x := (σ₀.app t).toFunctor.obj η
          let h : (Un.2.app t).toFunctor.obj x = η :=
            congrArg (fun m : MnLift ⟶ MnLift => (m.app t).toFunctor.obj η)
              (universalSections_comp_proj Y n β i₀)
          (θe.hom.as.app t).toNatTrans.app η =
            (Un1.2.app t).toFunctor.map ((μ.hom.as.app t).toNatTrans.app η) ≫
              (θρ.hom.as.app t).toNatTrans.app x ≫ (Q.app t).toFunctor.map (eqToHom h)) ∧
        (∀ (S : B) (η : Mn.obj ⟨op S⟩),
          let y := (e.app ⟨op S⟩).toFunctor.obj η
          let secY : S.left ⟶ y.fst.obj.of.obj.curve.total :=
            CategoryTheory.yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)
          let θeCurve : y.fst.obj.of.obj.curve.total ⟶
              ((qSlice.app ⟨op S⟩).toFunctor.obj η).obj.of.obj.curve.total :=
            ((θe.hom.as.app ⟨op S⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
          secY ≫ θeCurve =
            η.obj.of.obj.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫
              rContraction S η) := by
  intro B Mn Mn1 MnLift Un Un1 i₀ σ₀ qSlice rContraction hFibers hBaseChange ρ θρ hCurve
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  haveI : (degreeStableMapProperty Y (m + 1) β).IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y (m + 1) β
  haveI : (degreeStableMapProperty Y (m + 1 - 1) β).IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y (m + 1 - 1) β
  haveI : (degreeStableMapProperty Y m β).IsClosedUnderMapObj := degreeStableMapProperty_isClosed Y m β
  obtain ⟨θe, hθecomp⟩ := firstMarkSliceSectionComparison θρ
    (universalSections_comp_proj Y (m + 1) β
      (Fin.cast (show m + 1 - 1 + 1 = m + 1 by omega) (0 : Fin (m + 1 - 1 + 1))))
  have hEquiv : ∀ S : Over (Spec (.of ℂ)),
      ((σ₀ ≫ ρ).app ⟨op S⟩).toFunctor.IsEquivalence :=
    firstMarkSliceFibreEquivalence Y β m hn hβn qSlice rContraction hFibers ρ θρ hCurve
      θe hθecomp
  refine ⟨_, θe, hEquiv, ⟨Iso.refl _, ?_⟩, ?_⟩
  · intro S η
    exact hθecomp (LocallyDiscrete.mk (op S)) η
  · intro S η
    exact firstMarkSliceSectionEq Y β (m + 1) hn qSlice rContraction ρ θρ hCurve
      _ θe (Iso.refl _) (fun t η => hθecomp t η) S η

end HodgeAtoms.Stack
