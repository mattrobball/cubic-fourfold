module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Over

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w w'

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the inverse of `markedCurveStackLiftToFamiliesApp`. -/
private def familiesToMarkedLiftNaturality (n : ℕ) (S : Scheme.{0})
    {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T') :
    (((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map f ≫
        (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj T')) ⋙ ULiftHom.up).toCatHom ≅
      (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj T)) ⋙ ULiftHom.up).toCatHom ≫
        (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp
          catULift.{1}).map f) :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    (by
      intro X Y g
      simp only [Category.comp_id, Category.id_comp, Functor.comp_map]
      apply ULift.ext
      simp [catULift, StrictPseudofunctor.mk'', Pseudofunctor.comp, PrelaxFunctor.comp,
        Functor.toPseudofunctor_map, markedCurveStack, Pseudofunctor.shrinkHoms,
        ← ShrinkHoms.functor_map, shrinkHoms_inverse_map_functor_map]
      show (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj T'))).map
        (((markedCurveFamilies.{0} n).map
          ((Over.forget S).op.toPseudofunctor.map f)).toFunctor.map g) =
        ((markedCurveStack.{0} n).map
          ((Over.forget S).op.toPseudofunctor.map f)).toFunctor.map
          ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
            ((Over.forget S).op.toPseudofunctor.obj T))).map g)
      simp only [markedCurveStack, Pseudofunctor.shrinkHoms, Functor.toCatHom_toFunctor,
        Functor.comp_map, shrinkHoms_inverse_map_functor_map]))

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `markedCurveStackLiftToFamilies`: from large marked-curve families
over schemes over `S` to the universe lift of the small marked-curve stack. -/
private noncomputable def familiesToMarkedLift (n : ℕ) (S : Scheme.{0}) :
    ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)) ⟶
      (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp
        catULift.{1}) where
  app T := (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj T)) ⋙ ULiftHom.up).toCatHom
  naturality := familiesToMarkedLiftNaturality n S
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp [familiesToMarkedLiftNaturality]
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    ext x
    let p := (Over.forget S).op.toPseudofunctor
    let F := markedCurveFamilies.{0} n
    have hp : ((Over.forget S).op.toPseudofunctor.mapId a).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (𝟙 a)) := rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app, familiesToMarkedLiftNaturality,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Iso.refl_hom, Pseudofunctor.comp_mapId, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, hp, PrelaxFunctor.map₂_id, Cat.Hom₂.id_app,
      Functor.toCatHom_toFunctor, Functor.comp_map, Functor.map_comp]
    simp only [Category.comp_id, Category.id_comp, catULift, StrictPseudofunctor.mk'',
      eqToIso.hom, eqToHom_refl, NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    apply ULift.ext
    change 𝟙 _ ≫ 𝟙 _ ≫ (((markedCurveStack.{0} n).mapId
        ((Over.forget S).op.toPseudofunctor.obj a)).hom.toNatTrans.app
      ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).obj x)) =
      (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).map (𝟙 _) ≫ (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).map
        (((markedCurveFamilies.{0} n).mapId
          ((Over.forget S).op.toPseudofunctor.obj a)).hom.toNatTrans.app x)
    simp only [Category.id_comp, Category.comp_id, Functor.map_id]
    simp only [markedCurveStack, Pseudofunctor.shrinkHoms, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.mapIso_hom,
      Cat.Hom.toNatIso_hom, Functor.map_id, Category.comp_id, Category.id_comp]
    rw [← Functor.map_comp, Category.id_comp]
    rfl
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    let p := (Over.forget S).op.toPseudofunctor
    let F := markedCurveFamilies.{0} n
    have hp : ((Over.forget S).op.toPseudofunctor.mapComp f g).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (f ≫ g)) := rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app, familiesToMarkedLiftNaturality,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
      NatIso.ofComponents_hom_app, Iso.refl_hom, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      PrelaxFunctor.map₂Iso_hom, hp, PrelaxFunctor.map₂_id, Cat.Hom₂.id_app,
      Functor.toCatHom_toFunctor, Functor.comp_map, Functor.map_comp]
    simp only [Category.comp_id, Category.id_comp, catULift, StrictPseudofunctor.mk'',
      eqToIso.hom, eqToHom_refl, NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    apply ULift.ext
    change 𝟙 _ ≫ 𝟙 _ ≫ (((markedCurveStack.{0} n).mapComp
          ((Over.forget S).op.toPseudofunctor.map f)
          ((Over.forget S).op.toPseudofunctor.map g)).hom.toNatTrans.app
        ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj a))).obj x)) =
      ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj c))).map (𝟙 _) ≫ (ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj c))).map
        (((markedCurveFamilies.{0} n).mapComp
          ((Over.forget S).op.toPseudofunctor.map f)
          ((Over.forget S).op.toPseudofunctor.map g)).hom.toNatTrans.app x)) ≫ 𝟙 _ ≫
        (((markedCurveStack.{0} n).map
          ((Over.forget S).op.toPseudofunctor.map g)).toFunctor.map
          (𝟙 ((ShrinkHoms.functor ((markedCurveFamilies.{0} n).obj ((Over.forget S).op.toPseudofunctor.obj b))).obj
            (((markedCurveFamilies.{0} n).map
              ((Over.forget S).op.toPseudofunctor.map f)).toFunctor.obj x))))
    simp only [Category.id_comp, Category.comp_id, Functor.map_id]
    simp only [markedCurveStack, Pseudofunctor.shrinkHoms, Cat.Hom.isoMk_hom,
      NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.mapIso_hom,
      Cat.Hom.toNatIso_hom, Functor.map_id, Category.comp_id, Category.id_comp]
    rw [← Functor.map_comp, Category.id_comp]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- `familiesToMarkedLift` followed by `markedCurveStackLiftToFamilies` is the identity:
the shrink-homs and ULift transports cancel componentwise. -/
private noncomputable def familiesToMarkedLift_comp_marked (n : ℕ) (S : Scheme.{0}) :
    familiesToMarkedLift n S ≫ markedCurveStackLiftToFamilies n S ≅
      𝟙 ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun t => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y g
      simp only [Category.comp_id, Category.id_comp, Cat.Hom.comp_toFunctor,
        Functor.comp_map, Functor.id_map, Iso.refl_hom]
      dsimp only [familiesToMarkedLift, markedCurveStackLiftToFamilies,
        markedCurveStackLiftToFamiliesApp, Pseudofunctor.StrongTrans.toOplax,
        Oplax.StrongTrans.toOplax]
      simp only [Functor.toCatHom_toFunctor, Functor.comp_map]
      rw [show ULiftHom.down.map (ULiftHom.up.map
          ((ShrinkHoms.functor
            (((markedCurveFamilies.{0} n).obj
              ((Over.forget S).op.toPseudofunctor.obj t)))).map g)) =
          (ShrinkHoms.functor
            (((markedCurveFamilies.{0} n).obj
              ((Over.forget S).op.toPseudofunctor.obj t)))).map g from rfl]
      exact shrinkHoms_inverse_map_functor_map.{0}
        (C := ((markedCurveFamilies.{0} n).obj
          ((Over.forget S).op.toPseudofunctor.obj t))) g)))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      ext x
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      simp [familiesToMarkedLift, markedCurveStackLiftToFamilies,
        familiesToMarkedLiftNaturality, markedCurveStackLiftToFamiliesNaturality]
      exact (Category.comp_id _).trans
        (CategoryTheory.Functor.map_id
          (((Over.forget S).op.toPseudofunctor.comp
            (markedCurveFamilies.{0} n)).map f).toFunctor _).symm)

/-- The forgetful map lifted to small marked curves, with its comparison cell. -/
private theorem slice_forgetful_exists
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        prestableCurveStack n (Spec (.of ℂ) : Scheme.{0}),
      Nonempty (liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
        degreeForgetfulMorphism Y n β) := by
  let S : Scheme.{0} := Spec (.of ℂ)
  letI := degreeStableMapProperty_isClosed Y n β
  let ζ := degreeForgetfulMorphism Y n β ≫ familiesToMarkedLift n S
  refine ⟨unliftStrongTrans ζ, ⟨?_⟩⟩
  have hη : ζ ≅ liftStrongTrans (unliftStrongTrans ζ) :=
    Pseudofunctor.StrongTrans.isoMk (liftUnliftStrongTransAppIso ζ)
      (fun f => liftUnliftStrongTransAppIso_naturality _ f)
  exact (Bicategory.whiskerRightIso hη.symm (markedCurveStackLiftToFamilies n S)) ≪≫
    (Bicategory.associator _ _ _) ≪≫
    (Bicategory.whiskerLeftIso _ (familiesToMarkedLift_comp_marked n S)) ≪≫
    Bicategory.rightUnitor _

/-- The slice-level data of the stable-map comparison square exist: a slice forgetful map
realizing the degree-β forgetful morphism, stack structures on the prestable-curve stack and
its universal curve, the canonical slice inclusions, extensions of the forgetful map and the
universal projection to all schemes, the map to marked curves, and the comparison cells. -/
@[blueprint "stable_map_square_slice_data"]
theorem stableMapSquare_sliceData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let B₀ := prestableCurveStack n S
    let C₀ := (universalPrestableCurve.{0} n).over S
    let q₀ := (universalPrestableCurve.{0} n).projectionOver S
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    ∃ (p₀ : M₀ ⟶ B₀)
      (_mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅
        degreeForgetfulMorphism Y n β)
      (_hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
      (_hBS : B₀.IsStack (Scheme.fppfTopology.over S))
      (_hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
      (_hCS : C₀.IsStack (Scheme.fppfTopology.over S))
      (iM : M₀ ⟶ abs.comp (sliceExtension M₀))
      (iB : B₀ ⟶ abs.comp (sliceExtension B₀))
      (iC : C₀ ⟶ abs.comp (sliceExtension C₀))
      (p : sliceExtension M₀ ⟶ sliceExtension B₀)
      (q : sliceExtension C₀ ⟶ sliceExtension B₀)
      (bCurve : sliceExtension B₀ ⟶ markedCurveStack n)
      (_ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
      (_ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
      (_iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
      IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧
      IsSliceInclusion.{1, 0, 0, 1} B₀ iB ∧
      IsSliceInclusion.{1, 0, 0, 1} C₀ iC := by
  intro S M₀ B₀ C₀ q₀ abs
  obtain ⟨p₀, ⟨mp⟩⟩ := slice_forgetful_exists Y n β
  have hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩) := fun T =>
    (universalPrestableCurve.{0} n).data.base_isGroupoid T.unop.left
  have hBS : B₀.IsStack (Scheme.fppfTopology.over S) := by
    haveI := markedCurveStack_isStack n
    show ((markedCurveStack.{0} n).over S).IsStack (Scheme.fppfTopology.over S)
    exact Pseudofunctor.isStack_over _ _ _
  have hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩) := fun T =>
    (universalPrestableCurve.{0} n).data.isGroupoid T.unop.left
  have hCS : C₀.IsStack (Scheme.fppfTopology.over S) := by
    haveI := (universalPrestableCurve.{0} n).isStack
    show (((universalPrestableCurve.{0} n).data.curve).over S).IsStack
      (Scheme.fppfTopology.over S)
    exact Pseudofunctor.isStack_over _ _ _
  obtain ⟨iM, hM⟩ := exists_isSliceInclusion M₀
  obtain ⟨iB, hB⟩ := exists_isSliceInclusion B₀
  obtain ⟨iC, hC⟩ := exists_isSliceInclusion C₀
  obtain ⟨L, ⟨ib⟩⟩ := exists_extension_of_sliceInclusion
    (V := markedCurveStack.{0} n)
    (fun U => (universalPrestableCurve.{0} n).data.base_isGroupoid U.unop) hB (𝟙 B₀)
  obtain ⟨ip⟩ := sliceInclusion_mapIso p₀ hM hB
  obtain ⟨iq⟩ := sliceInclusion_mapIso q₀ hC hB
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, sliceExtensionMap p₀, sliceExtensionMap q₀,
    L, ib, ip, iq, hM, hB, hC⟩

end HodgeAtoms.Stack
