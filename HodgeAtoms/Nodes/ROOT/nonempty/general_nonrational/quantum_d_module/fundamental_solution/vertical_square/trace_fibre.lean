module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.morphism_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

universe u

theorem verticalMixedSliceBaseChange_aux {B : Scheme.{0}} (n : ℕ)
    (iC : (universalPrestableCurve.{0} n).over B ⟶
      (Over.forget B).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over B)))
    (iB : prestableCurveStack n B ⟶
      (Over.forget B).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n B)))
    (q : sliceExtension ((universalPrestableCurve.{0} n).over B) ⟶
      sliceExtension (prestableCurveStack n B))
    (bCurve : sliceExtension (prestableCurveStack n B) ⟶ markedCurveStack n)
    (ib : iB ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 _)
    (iq : iC ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft q ≅
      (universalPrestableCurve.{0} n).projectionOver B ≫ iB)
    (hiC : IsSliceInclusion.{1, 0, 0, 1} _ iC)
    (hiB : IsSliceInclusion.{1, 0, 0, 1} _ iB)
    (T : Scheme.{0})
    (tp : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n B))
    (R₀ : SpaceRep (universalPrestableCurve.{0} n).data.projection (tp ≫ bCurve)) :
    ∃ (R₁ : SpaceRep q tp) (eR₁ : R₁.space ≅ R₀.space), eR₁.hom ≫ R₀.toBase = R₁.toBase := by
  have hsectFaith : ∀ b : Scheme.{0}ᵒᵖ,
      (((universalPrestableCurve.{0} n).data.projection.app ⟨b⟩).toFunctor).Faithful :=
    fun _ => ⟨fun hfg => Functor.Elements.hom_ext hfg⟩
  exact spaceRep_sliceBaseChange (S := B)
    (universalPrestableCurve.{0} n).data.projection
    (UniversalPrestableCurve.isRepresentable (universalPrestableCurve.{0} n)).1
    (UniversalPrestableCurve.isRepresentable (universalPrestableCurve.{0} n)).2.1
    hsectFaith iC iB q bCurve ib iq hiC hiB tp R₀

theorem verticalMixedModelOfComp_aux {X' S' F' : StackInGroupoids.{0}}
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (w : F'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
    (R₁ : SpaceRep w (t ≫ f')) (C : Scheme.{0}) (f : C ⟶ T)
    (e : R₁.space ≅ yoneda.obj C) (he : e.hom ≫ yoneda.map f = R₁.toBase) :
    ∃ (R₂ : SpaceRep (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f' w) t)
      (e₂ : R₂.space ≅ yoneda.obj C), e₂.hom ≫ yoneda.map f = R₂.toBase := by
  obtain ⟨R₂, h₂eq, he₂'⟩ := spaceRep_twoFiberProduct_fst f' w t R₁
  let e₂' : R₂.space ≅ R₁.space := eqToIso h₂eq
  refine ⟨R₂, e₂' ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, he]
  exact he₂'.symm

theorem verticalMixedFibre_genusZero
    {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {moduli : StackOver (Spec (CommRingCat.of ℂ))}
    (Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)) :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
    let pp : StackInGroupoids.Hom moduli.X BB.X := Φ ≫ sliceExtensionMap p₀
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    let U := twoFibreProductStack pp qq
    let π : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst pp qq
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (t : StackInGroupoids.Hom (schemeStack (Spec (.of k))) moduli.X),
      ∃ (R : SpaceRep π t) (C : Scheme.{0}) (f : C ⟶ Spec (.of k)),
        PrestableFamily f ∧ GenusZero f ∧
        ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase := by
  intro BB CC pp qq U π k _ _ t
  let M₀ := stableMapSlicePseudofunctor Y.hom n
  let B₀ := prestableCurveStack n B
  let C₀ := (universalPrestableCurve.{0} n).over B
  let q₀ := (universalPrestableCurve.{0} n).projectionOver B
  obtain ⟨iM, hiM⟩ := exists_isSliceInclusion M₀
  obtain ⟨iB, hiB⟩ := exists_isSliceInclusion B₀
  obtain ⟨iC, hiC⟩ := exists_isSliceInclusion C₀
  obtain ⟨bCurve, ⟨ib⟩⟩ := exists_extension_of_sliceInclusion
    (V := markedCurveStack.{0} n)
    (fun V => (universalPrestableCurve.{0} n).data.base_isGroupoid V.unop) hiB (𝟙 B₀)
  obtain ⟨ip⟩ := sliceInclusion_mapIso p₀ hiM hiB
  obtain ⟨iq⟩ := sliceInclusion_mapIso q₀ hiC hiB
  have familySpaceIso : ∀ {T : Scheme.{0}} {x y : (markedCurveFamilies.{0} n).obj ⟨op T⟩},
      (x ⟶ y) → ∃ e : x.obj.of.space.left.obj ≅ y.obj.of.space.left.obj,
        e.hom ≫ y.obj.of.space.hom.hom = x.obj.of.space.hom.hom :=
    fun f => ⟨⟨f.hom.iso.hom.1.left.hom, f.hom.iso.inv.1.left.hom,
      congrArg (fun m => m.1.left.hom) f.hom.iso.hom_inv_id,
      congrArg (fun m => m.1.left.hom) f.hom.iso.inv_hom_id⟩,
      congrArg InducedCategory.Hom.hom (Over.w f.hom.iso.hom.1)⟩
  let tΦ : (schemeStack (Spec (.of k))).toSchPseudofunctor ⟶ sliceExtension M₀ := t ≫ Φ
  let a := (tΦ.app ⟨op (Spec (.of k))⟩).toFunctor.obj ⟨⟨𝟙 (Spec (.of k))⟩⟩
  let g : Spec (.of k) ⟶ B := SliceExtension.g a
  let s : LocallyDiscrete (Over B)ᵒᵖ := ⟨op (Over.mk g)⟩
  obtain ⟨ξ, hξ₀⟩ : ∃ ξ : M₀.obj ⟨op (Over.mk g)⟩, SliceExtension.mk g ξ = a :=
    ⟨_, SliceExtension.mk_eta a⟩
  have hξ : (iM.app s).toFunctor.obj ξ = a :=
    (congrArg (fun F => F.obj ξ) (hiM.choose (Over.mk g))).trans hξ₀
  let α : (bCurve.app ⟨op (Spec (.of k))⟩).toFunctor.obj
        (((sliceExtensionMap p₀).app ⟨op (Spec (.of k))⟩).toFunctor.obj a) ≅
      (p₀.app s).toFunctor.obj ξ :=
    (bCurve.app ⟨op (Spec (.of k))⟩).toFunctor.mapIso
      (((sliceExtensionMap p₀).app ⟨op (Spec (.of k))⟩).toFunctor.mapIso (eqToIso hξ.symm) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip s)).app ξ) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ib s)).app ((p₀.app s).toFunctor.obj ξ)
  obtain ⟨e₁, h₁⟩ := familySpaceIso ((ShrinkHoms.inverse _).map α.hom)
  obtain ⟨e₂, h₂⟩ := familySpaceIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mp s)).app (ULiftHom.objUp.{1, 0} ξ)).hom
  let C := ξ.obj.of.obj.curve.total
  let f := ξ.obj.of.obj.curve.toBase
  have hf : PrestableFamily f := ξ.obj.of.obj.curve.prestableFamily
  have hgenus : GenusZero f := ξ.obj.of.property
  let tpSlice : (schemeStack (Spec (.of k))).toSchPseudofunctor ⟶ sliceExtension B₀ := t ≫ pp
  let qSlice : sliceExtension C₀ ⟶ sliceExtension B₀ := sliceExtensionMap q₀
  have hCeq : (e₁ ≪≫ e₂).hom ≫ yoneda.map f =
      (MarkedCurveSections.familyOf (((tpSlice ≫ bCurve).app ⟨op (Spec (.of k))⟩).toFunctor.obj
        (show (schemeStack (Spec (.of k))).toSchPseudofunctor.obj ⟨op (Spec (.of k))⟩ from
          ⟨⟨𝟙 (Spec (.of k))⟩⟩))).space.hom.hom :=
    (Category.assoc _ _ _).trans ((congrArg (e₁.hom ≫ ·) h₂).trans h₁)
  obtain ⟨R₀, e₀, he₀, -, -, -, -⟩ :=
    (universalPrestableCurve.{0} n).fibres (Spec (.of k)) (tpSlice ≫ bCurve)
  obtain ⟨R₁, eR₁, heR₁⟩ := verticalMixedSliceBaseChange_aux n iC iB qSlice bCurve ib iq hiC hiB
    (Spec (.of k)) tpSlice R₀
  have he₀' : e₀.inv ≫ (MarkedCurveSections.familyOf
      (((tpSlice ≫ bCurve).app ⟨op (Spec (.of k))⟩).toFunctor.obj
        (show (schemeStack (Spec (.of k))).toSchPseudofunctor.obj ⟨op (Spec (.of k))⟩ from
          ⟨⟨𝟙 (Spec (.of k))⟩⟩))).space.hom.hom =
      R₀.toBase := by
    rw [← he₀, Iso.inv_hom_id_assoc]
  have hR₁_eq : (eR₁ ≪≫ e₀.symm ≪≫ (e₁ ≪≫ e₂)).hom ≫ yoneda.map f = R₁.toBase := by
    dsimp only [Iso.trans_hom] at hCeq
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [← Category.assoc e₁.hom, hCeq, he₀', heR₁]
  obtain ⟨R₂, e₂_tot, he₂_tot⟩ := verticalMixedModelOfComp_aux pp qq t R₁ C f
    (eR₁ ≪≫ e₀.symm ≪≫ (e₁ ≪≫ e₂)) hR₁_eq
  exact ⟨R₂, C, f, hf, hgenus, e₂_tot, he₂_tot⟩

end HodgeAtoms.Stack
