module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.projectionOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve_public.universalPrestableCurve_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.forgetfulMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.universal_curve_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An arrow of marked families gives an isomorphism of total spaces over `T`. -/
private theorem familySpaceIso {n : ℕ} {T : Scheme.{0}} {x y : (markedCurveFamilies.{0} n).obj ⟨op T⟩}
    (f : x ⟶ y) : ∃ e : x.obj.of.space.left.obj ≅ y.obj.of.space.left.obj,
      e.hom ≫ y.obj.of.space.hom.hom = x.obj.of.space.hom.hom :=
  ⟨⟨f.hom.iso.hom.1.left.hom, f.hom.iso.inv.1.left.hom,
    congrArg (fun m => m.1.left.hom) f.hom.iso.hom_inv_id,
    congrArg (fun m => m.1.left.hom) f.hom.iso.inv_hom_id⟩,
    congrArg InducedCategory.Hom.hom (Over.w f.hom.iso.hom.1)⟩

/-- A scheme model passes along isomorphisms of presheaves over `T`. -/
private theorem modelTransport {X Z D : SchemePresheaf.{0}} {T C : Scheme.{0}}
    {x : X ⟶ yoneda.obj T} {z : Z ⟶ yoneda.obj T} {d : D ⟶ yoneda.obj T}
    (e₁ : X ≅ Z) (he₁ : e₁.hom ≫ z = x) (e₀ : D ≅ Z) (he₀ : e₀.hom ≫ z = d) (f : C ⟶ T)
    (eC : D ≅ yoneda.obj C) (heC : eC.hom ≫ yoneda.map f = d) :
    ∃ e : X ≅ yoneda.obj C, e.hom ≫ yoneda.map f = x := by
  subst he₁ he₀
  refine ⟨e₁ ≪≫ e₀.symm ≪≫ eC, ?_⟩
  simp [heC]

set_option backward.isDefEq.respectTransparency false in
/-- The curve classified by a point of the extended stable-map functor is the scheme curve of
the stable map. -/
private theorem classifiedCurve {B Y : Scheme.{0}} (y : Y ⟶ B) (n : ℕ)
    (p₀ : stableMapSlicePseudofunctor y n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism y n)
    (iM : stableMapSlicePseudofunctor y n ⟶ (Over.forget B).op.toPseudofunctor.comp
      (sliceExtension (stableMapSlicePseudofunctor y n)))
    (iB : prestableCurveStack n B ⟶ (Over.forget B).op.toPseudofunctor.comp
      (sliceExtension (prestableCurveStack n B)))
    (p : sliceExtension (stableMapSlicePseudofunctor y n) ⟶
      sliceExtension (prestableCurveStack n B))
    (b : sliceExtension (prestableCurveStack n B) ⟶ markedCurveStack n)
    (ib : iB ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft b ≅ 𝟙 (prestableCurveStack n B))
    (ip : iM ≫ (Over.forget B).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
    (hiM : IsSliceInclusion.{1, 0, 0, 1} (stableMapSlicePseudofunctor y n) iM)
    (T : Scheme.{0})
    (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor y n)) :
    let D := MarkedCurveSections.familyOf
      ((((t ≫ p) ≫ b).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    ∃ (C : Scheme.{0}) (f : C ⟶ T), TauCeti.AlgebraicGeometry.PrestableFamily f ∧
      ∃ e : D.space.left.obj ≅ yoneda.obj C, e.hom ≫ yoneda.map f = D.space.hom.hom := by
  intro D
  let a := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let g : T ⟶ B := SliceExtension.g a
  let s : LocallyDiscrete (Over B)ᵒᵖ := ⟨op (Over.mk g)⟩
  obtain ⟨ξ, hξ₀⟩ : ∃ ξ : (stableMapSlicePseudofunctor y n).obj ⟨op (Over.mk g)⟩,
      SliceExtension.mk g ξ = a := ⟨_, SliceExtension.mk_eta a⟩
  have hξ : (iM.app s).toFunctor.obj ξ = a :=
    (congrArg (fun F => F.obj ξ) (hiM.choose (Over.mk g))).trans hξ₀
  let α : (b.app ⟨op T⟩).toFunctor.obj ((p.app ⟨op T⟩).toFunctor.obj a) ≅
      (p₀.app s).toFunctor.obj ξ :=
    (b.app ⟨op T⟩).toFunctor.mapIso
      ((p.app ⟨op T⟩).toFunctor.mapIso (eqToIso hξ.symm) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip s)).app ξ) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ib s)).app ((p₀.app s).toFunctor.obj ξ)
  obtain ⟨e₁, h₁⟩ := familySpaceIso ((ShrinkHoms.inverse _).map α.hom)
  obtain ⟨e₂, h₂⟩ := familySpaceIso
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp mp s)).app (ULiftHom.objUp.{1, 0} ξ)).hom
  refine ⟨ξ.obj.of.obj.curve.total, ξ.obj.of.obj.curve.toBase,
    ξ.obj.of.obj.curve.prestableFamily, e₁ ≪≫ e₂, ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (e₁.hom ≫ ·) h₂).trans h₁)

/-- Let `y : Y ⟶ B` be a morphism of schemes and let `p₀` forget the map of a stable map to `Y`.
For every scheme `T` over the extension of the functor of stable maps to `Y` over `B`, the
universal prestable curve over `B` pulls back to a prestable family of schemes over `T`. -/
theorem stableMapSlice_curveModel {B Y : Scheme.{0}} (y : Y ⟶ B) (n : ℕ)
    (p₀ : stableMapSlicePseudofunctor y n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism y n)
    (T : Scheme.{0})
    (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor y n)) :
    ∃ (R : SpaceRep (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))
        (t ≫ sliceExtensionMap p₀)) (C : Scheme.{0}) (f : C ⟶ T),
      TauCeti.AlgebraicGeometry.PrestableFamily f ∧
      ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map f = R.toBase := by
  obtain ⟨iB, b, hB, ⟨ib⟩, h⟩ := exists_universalCurveSlice_classifying B n
  obtain ⟨iM, hM⟩ := exists_isSliceInclusion (stableMapSlicePseudofunctor y n)
  obtain ⟨ip⟩ := sliceInclusion_mapIso p₀ hM hB
  obtain ⟨C, f, hf, eC, heC⟩ :=
    classifiedCurve y n p₀ mp iM iB (sliceExtensionMap p₀) b ib ip hM T t
  obtain ⟨R₀, e₀, he₀, -⟩ :=
    (universalPrestableCurve.{0} n).fibres T ((t ≫ sliceExtensionMap p₀) ≫ b)
  obtain ⟨R₁, e₁, he₁⟩ := h T (t ≫ sliceExtensionMap p₀) R₀
  exact ⟨R₁, C, f, hf, modelTransport e₁ he₁ e₀ he₀ f eC heC⟩

end HodgeAtoms.Stack
