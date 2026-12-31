module

public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.summand_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.lift_comp_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.classifying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.coherent_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.map_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.pullback_strict_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import StacksFrontier.CategoryTheory.TwoFibreProduct.InducedFunctor
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.cartesian_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.summand_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.absolute_relabel

import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatGroupoid
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.lifted_slice

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- Transporting a relative point along a family isomorphism and then
projecting computes its image under a universal curve comparison. -/
@[blueprint "HodgeAtoms.Stack.stableMap_curve_chart_value"]
theorem stableMap_curve_chart_value
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : Over (Spec (.of ℂ)))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op C⟩)
    (g : StackInGroupoids.Hom (schemeStack η.obj.of.obj.curve.total) p.U) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let M := M₀.comp catULift.{1}
    let U₀ := tautologicalCurve Y n β
    let curve := η.obj.of.obj.curve
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
  let absolute := fun S : Scheme.{0} => (schemeStack S).toSchPseudofunctor.comp catULift.{1}
  let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
    (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1,1} ⟨⟨b⟩⟩)
  let point := fun {R S : B} (b : R ⟶ S) =>
    (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1,1} ⟨⟨b⟩⟩)
  let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
    pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1,1} x)
  let ξ : M.obj ⟨op C⟩ := η
  ∀ (cl : h C ⟶ M) (atId : (cl.app ⟨op C⟩).toFunctor.obj (point (𝟙 C)) ≅ ξ),
    let P := TauCeti.Stack.twoFiberProduct.{0, 1} cl U₀.2
    let atPoint := fun {T : B} (b : T ⟶ C) =>
      (Cat.Hom.toNatIso (cl.naturality b.op.toLoc)).app (point (𝟙 C)) ≪≫
        (M.map b.op.toLoc).toFunctor.mapIso atId
    ∀ (val : ∀ T : B, P.obj ⟨op T⟩ → (T.left ⟶ curve.total)),
    (∀ (T : B) (y : P.obj ⟨op T⟩),
      let z := yoneda.preimage (y.snd.snd.val.section_.hom ≫ y.snd.iso.inv.hom.iso.hom.1.left.hom)
      val T y = z ≫ (y.iso.inv ≫ (atPoint (arrow y.fst)).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst curve.toBase (arrow y.fst).left) →
    (∀ (T : B) (y : P.obj ⟨op T⟩) (t : T.left ⟶ curve.total), val T y = t →
      Nonempty (((liftStrongTrans.{1} g).app ⟨op T.left⟩).toFunctor.obj (absolutePoint t) ≅
        (p.eU.app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := U₀.1) T.hom y.snd))) →
      (∀ (T : Over (Spec (.of ℂ))) (b : T ⟶ C)
        (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩)
        (φ : x.fst ≅ (((degreeStableMapProperty Y n β).fullsubcategory.comp
          catULift.{1}).map b.op.toLoc).toFunctor.obj η),
        let z := yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let t := z ≫ φ.hom.down.hom.iso.hom.hom.curve.hom ≫ pullback.fst curve.toBase b.left
        Nonempty ((g.app ⟨op T.left⟩).toFunctor.obj ⟨⟨t⟩⟩ ≅
          ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
            (SliceExtension.mk (F := (tautologicalCurve Y n β).1) T.hom x)))) := by
  have := degreeStableMapProperty_isClosed Y n β
  intro B M₀ M U₀ curve h absolute absolutePoint point arrow ξ cl atId P atPoint val hCurveMap heval
  intro T b x φ z t
  let atB : (cl.app ⟨op T⟩).toFunctor.obj (point b) ≅
      (M.map b.op.toLoc).toFunctor.obj ξ :=
    (Cat.Hom.toNatIso (cl.naturality b.op.toLoc)).app (point (𝟙 C)) ≪≫
      (M.map b.op.toLoc).toFunctor.mapIso atId
  let y_t : (TauCeti.Stack.twoFiberProduct.{0, 1} cl U₀.2).obj ⟨op T⟩ :=
    ⟨point b, x, atB ≪≫ φ.symm⟩
  have hval : val T y_t = t := by
    have h := hCurveMap T y_t
    have he : y_t.iso.inv ≫ atB.hom = φ.hom := by
      change (φ.hom ≫ atB.inv) ≫ atB.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h' := congrArg (fun k => z ≫ k.down.hom.iso.hom.hom.curve.hom ≫
      pullback.fst curve.toBase b.left) he
    exact h.trans h'
  obtain ⟨upIso⟩ := heval T y_t t hval
  exact ⟨ULiftHom.down.mapIso upIso⟩

/-- A lifted identification on the classifying point gives the marking
comparison on the entire scheme by Yoneda. -/
@[blueprint "HodgeAtoms.Stack.stableMap_curve_chart_mark"]
theorem stableMap_curve_chart_mark
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : Over (Spec (.of ℂ)))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (L : StackInGroupoids.Hom (schemeStack C.left) (stableMapDMRealization Y n β).X)
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op C⟩)
    (g : StackInGroupoids.Hom (schemeStack η.obj.of.obj.curve.total) p.U) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let curve := η.obj.of.obj.curve
  let absolute := fun S : Scheme.{0} => (schemeStack S).toSchPseudofunctor.comp catULift.{1}
  let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
    (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1,1} ⟨⟨b⟩⟩)
  ∀ (z : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op C⟩),
    let y := ((universalSections Y n β i).app ⟨op C⟩).toFunctor.obj z
    ((p.jM.app ⟨op C⟩).toFunctor.obj z ≅
      ULiftHom.objUp.{1,1} ((L.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩)) →
    (((liftStrongTrans.{1} ((schemeStackMap (curve.marking i)).vcomp g)).app
        ⟨op C.left⟩).toFunctor.obj (absolutePoint (𝟙 C.left)) ≅
      (p.eU.app ⟨op C.left⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y n β).1) C.hom y)) →
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C.left).toSchPseudofunctor)
          (G := p.U.toSchPseudofunctor))
        ((schemeStackMap (curve.marking i)).vcomp g) (L.vcomp (p.σ i))) := by
  have := degreeStableMapProperty_isClosed Y n β
  intro curve absolute absolutePoint z y ziso hLHS_up
  let U₀ := tautologicalCurve Y n β
  have hiU := p.isSliceInclusion_iU
  obtain ⟨hσ_iso⟩ := p.sections_on_slice i
  have hRHS_up : ((liftStrongTrans.{1} (L.vcomp (p.σ i))).app ⟨op C.left⟩).toFunctor.obj
        (absolutePoint (𝟙 C.left)) ≅
      (p.eU.app ⟨op C.left⟩).toFunctor.obj (SliceExtension.mk (F := U₀.1) C.hom y) := by
    have step2 := ((liftStrongTrans.{1} (p.σ i)).app ⟨op C.left⟩).toFunctor.mapIso ziso.symm
    have step3 : ((liftStrongTrans.{1} (p.σ i)).app ⟨op C.left⟩).toFunctor.obj
          ((p.jM.app ⟨op C⟩).toFunctor.obj z) ≅
        (p.eU.app ⟨op C.left⟩).toFunctor.obj ((p.iU.app ⟨op C⟩).toFunctor.obj y) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hσ_iso ⟨op C⟩)).app z
    have step4 : (p.eU.app ⟨op C.left⟩).toFunctor.obj ((p.iU.app ⟨op C⟩).toFunctor.obj y) ≅
        (p.eU.app ⟨op C.left⟩).toFunctor.obj (SliceExtension.mk (F := U₀.1) C.hom y) :=
      (p.eU.app ⟨op C.left⟩).toFunctor.mapIso (eqToIso (Functor.congr_obj (hiU.choose C) y))
    exact step2 ≪≫ step3 ≪≫ step4
  let hBoth := hLHS_up ≪≫ hRHS_up.symm
  let hDown : (((schemeStackMap (curve.marking i)).vcomp g).app ⟨op C.left⟩).toFunctor.obj
        ⟨⟨𝟙 C.left⟩⟩ ≅
      ((L.vcomp (p.σ i)).app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ :=
    { hom := hBoth.hom.down
      inv := hBoth.inv.down
      hom_inv_id := congrArg ULift.down hBoth.hom_inv_id
      inv_hom_id := congrArg ULift.down hBoth.inv_hom_id }
  exact ⟨(StackInGroupoids.yonedaEquiv C.left p.U).functor.preimageIso hDown⟩

/-- The universal curve over the classified family identifies every
point of the total scheme with the corresponding transported section. -/
@[blueprint "HodgeAtoms.Stack.stableMap_curve_chart_point"]
theorem stableMap_curve_chart_point
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : Over (Spec (.of ℂ)))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (L : StackInGroupoids.Hom (schemeStack C.left) (stableMapDMRealization Y n β).X)
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op C⟩)
    (hL : letI := degreeStableMapProperty_isClosed Y n β
      Nonempty ((L.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
        SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory) C.hom η)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let curve := η.obj.of.obj.curve
    ∃ g : StackInGroupoids.Hom (schemeStack curve.total) p.U,
      IsTwoCartesian g (schemeStackMap curve.toBase) p.π L ∧
      (∀ (T : Over (Spec (.of ℂ))) (b : T ⟶ C)
        (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩)
        (φ : x.fst ≅ (((degreeStableMapProperty Y n β).fullsubcategory.comp
          catULift.{1}).map b.op.toLoc).toFunctor.obj η),
        let z := yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
        let t := z ≫ φ.hom.down.hom.iso.hom.hom.curve.hom ≫ pullback.fst curve.toBase b.left
        Nonempty ((g.app ⟨op T.left⟩).toFunctor.obj ⟨⟨t⟩⟩ ≅
          ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
            (SliceExtension.mk (F := (tautologicalCurve Y n β).1) T.hom x)))) ∧
      ∀ i : Fin n, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C.left).toSchPseudofunctor)
          (G := p.U.toSchPseudofunctor))
        ((schemeStackMap (curve.marking i)).vcomp g) (L.vcomp (p.σ i))) := by
  classical
  have := degreeStableMapProperty_isClosed Y n β
  let B := Over (Spec (.of ℂ))
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := M₀.comp catULift.{1}
  let M_st := (stableMapDMRealization Y n β).X
  let U₀ := tautologicalCurve Y n β
  let mark := universalSections Y n β
  let abs : LocallyDiscrete Bᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
  let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
  let absolute := fun S : Scheme.{0} => (schemeStack S).toSchPseudofunctor.comp catULift.{1}
  let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
    (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1,1} ⟨⟨b⟩⟩)
  let point := fun {R S : B} (b : R ⟶ S) =>
    (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1,1} ⟨⟨b⟩⟩)
  let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
    pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1,1} x)
  let ξ : M.obj ⟨op C⟩ := η
  let curve := η.obj.of.obj.curve
  -- Step 1: Classifying maps and slice universal-family identification.
  choose cl atId_ne using fun (S : B) (ζ : M.obj ⟨op S⟩) =>
    exists_classifying_strongTrans.{1,0,1,1} M S ζ
  let atId : ∀ (S : B) (ζ : M.obj ⟨op S⟩),
      ((cl S ζ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ζ :=
    fun S ζ => Classical.choice (atId_ne S ζ)
  obtain ⟨e, hEquiv, hCurveMap, hMark, -⟩ :=
    universalFamilyIdentification_slice.{1,1,1,1,1} Y n β cl atId
  have hOver : ∀ (S R : B) (ζ : M.obj ⟨op S⟩)
      (x : (TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ζ) U₀.2).obj ⟨op R⟩),
      (arrow (((e S ζ).app ⟨op R⟩).toFunctor.obj x)).left ≫ ζ.obj.of.obj.curve.toBase =
        (arrow x.fst).left :=
    fun S R ζ x => (hCurveMap S R ζ x).1
  -- Step 2: Extension to all schemes, keeping `SummandStrictBaseChange` for `βProj`.
  choose represent hRepresentEquiv hRepresentPoint using
    fun S : B => sliceExtensionRepresentableSchemeStack S
  let ρ : (sliceExtension U₀.1).StrongTrans (sliceExtension U₀.1) :=
    Pseudofunctor.StrongTrans.id _
  have hIdEquiv : ∀ (R : Scheme.{0}), (ρ.app ⟨op R⟩).toFunctor.IsEquivalence := fun _ =>
    inferInstanceAs (Functor.IsEquivalence (𝟭 _))
  obtain ⟨projectionExtension, βProj, _, hβProjNatEq, hβProjBC, hηProjMod, _⟩ :=
    universalFamilyExtensionSummandStrict U₀.1 M U₀.2 (sliceExtension U₀.1) ρ hIdEquiv
  let projection := ρ.vcomp projectionExtension
  have hClassifyData : ∀ (S : B) (ζ : M.obj ⟨op S⟩),
      ∃ (classify : (absolute S.left).StrongTrans (sliceExtension M))
        (strictSζ : (sliceExtension (h S)).StrongTrans (sliceExtension M))
        (hObj : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)) (q : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictSζ.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g q) =
            SliceExtension.mk g (((cl S ζ).app ⟨op (Over.mk g)⟩).toFunctor.obj q))),
        CoherentSummands (cl S ζ) strictSζ hObj ∧
        Nonempty (@Iso _
          (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
            (G := sliceExtension M)) ((represent S).vcomp classify) strictSζ) := by
    intro S ζ
    obtain ⟨classify, βClass, hβClassAt, hβClassBC, hηClassMod, -⟩ :=
      extensionWithCoherentSummands (h S) M (cl S ζ) (absolute S.left)
        (represent S) (hRepresentEquiv S)
    exact ⟨classify, βClass, hβClassAt, hβClassBC, hηClassMod⟩
  choose classify strictS strictSObj strictSBC strictSiso using hClassifyData
  have hstrict : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := sliceExtension U₀.1) (G := sliceExtension M)) βProj projection) := ⟨(Classical.choice hηProjMod).symm⟩
  obtain ⟨equiv, hequivEquiv, hequivOver, -, hequivAgree⟩ :=
    universalFamilyExtensionPullbackEquivalence Y n β cl e hEquiv hOver
      represent hRepresentEquiv hRepresentPoint projection classify
      βProj hβProjNatEq
      ((pullbackEquivalence_projectionBaseChange_iff Y n β βProj hβProjNatEq).2
        (hβProjBC hβProjNatEq))
      hstrict strictS strictSObj strictSBC strictSiso
  -- Step 3: Compare `sliceExtension M` with `M_st.toSchPseudofunctor.comp catULift.{1}`.
  have hiM : IsSliceInclusion.{1, 0, 0, 1} M₀ p.iM := p.isSliceInclusion_iM
  have hiU : IsSliceInclusion.{1, 0, 1, 1} U₀.1 p.iU := p.isSliceInclusion_iU
  obtain ⟨eM, heM⟩ := p.exists_jM_iso_liftStrongTrans
  have heU : ∀ T : Scheme.{0}, (p.eU.app ⟨op T⟩).toFunctor.IsEquivalence := p.eU_isEquivalence
  obtain ⟨hπ_comp⟩ := p.projection_on_slice
  obtain ⟨iM_lift, hiM_lift⟩ := exists_isSliceInclusion.{1} M
  obtain ⟨cM, ⟨hcM_res⟩, hcM_equiv⟩ :=
    liftedSliceInclusion_equivalence (fun U => M_st.isGroupoid U.unop)
      hiM p.jM eM heM hiM_lift
  let hwhIso : ∀ {X₁ X₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      {f g : X₁ ⟶ X₂}, (f ≅ g) → (abs.whiskerLeft f ≅ abs.whiskerLeft g) := fun e =>
    { hom := abs.whiskerLeft₂ e.hom
      inv := abs.whiskerLeft₂ e.inv
      hom_inv_id := by rw [← abs.whiskerLeft₂_comp, Iso.hom_inv_id, abs.whiskerLeft₂_id]
      inv_hom_id := by rw [← abs.whiskerLeft₂_comp, Iso.inv_hom_id, abs.whiskerLeft₂_id] }
  -- Step 4: `e_right : projection ≫ cM ≅ p.eU ≫ liftStrongTrans.{1} p.π`.
  obtain ⟨hβProj_slice⟩ := sliceInclusion_iso_of_summandStrictBaseChange
    U₀.2 βProj hβProjNatEq (hβProjBC hβProjNatEq) hiU hiM_lift
  have e_right : projection ≫ cM ≅ p.eU ≫ liftStrongTrans.{1} p.π :=
    strongTransIsoOfSliceRestriction hiU
      (Bicategory.whiskerLeftIso p.iU (abs.whiskerLeftComp projection cM) ≪≫
        (α_ p.iU (abs.whiskerLeft projection) (abs.whiskerLeft cM)).symm ≪≫
        Bicategory.whiskerRightIso
          (Bicategory.whiskerLeftIso p.iU (hwhIso (Classical.choice hηProjMod)) ≪≫
            hβProj_slice)
          (abs.whiskerLeft cM) ≪≫
        α_ U₀.2 iM_lift (abs.whiskerLeft cM) ≪≫
        Bicategory.whiskerLeftIso U₀.2 hcM_res ≪≫
        hπ_comp.symm ≪≫
        α_ p.iU (abs.whiskerLeft p.eU) (abs.whiskerLeft (liftStrongTrans.{1} p.π)) ≪≫
        Bicategory.whiskerLeftIso p.iU (abs.whiskerLeftComp p.eU (liftStrongTrans.{1} p.π)).symm)
  -- Step 5: `e_bottom : classify C ξ ≫ cM ≅ liftStrongTrans.{1} L`.
  have hCls_atId : ((classify C ξ).app ⟨op C.left⟩).toFunctor.obj (absolutePoint (𝟙 C.left)) ≅
      SliceExtension.mk (F := M) C.hom (((cl C ξ).app ⟨op C⟩).toFunctor.obj (point (𝟙 C))) :=
    ((classify C ξ).app ⟨op C.left⟩).toFunctor.mapIso
        (eqToIso (hRepresentPoint C C.left C.hom (point (𝟙 C))).symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (Classical.choice (strictSiso C ξ)) ⟨op C.left⟩)).app
        (SliceExtension.mk (F := h C) C.hom (point (𝟙 C))) ≪≫
      eqToIso (strictSObj C ξ C.left C.hom (point (𝟙 C)))
  obtain ⟨hL_iso⟩ := hL
  let z := ((cl C ξ).app ⟨op C⟩).toFunctor.obj (point (𝟙 C))
  let up : (sliceExtension M₀).obj ⟨op C.left⟩ ⥤
      ((sliceExtension M₀).comp catULift.{1}).obj ⟨op C.left⟩ := ULiftHom.up
  let cL : absolute C.left ⟶ M_st.toSchPseudofunctor.comp catULift.{1} := classify C ξ ≫ cM
  let zcomp : (cL.app ⟨op C.left⟩).toFunctor.obj (absolutePoint (𝟙 C.left)) ≅
      (p.jM.app ⟨op C⟩).toFunctor.obj z :=
    (cM.app ⟨op C.left⟩).toFunctor.mapIso
        (hCls_atId ≪≫ eqToIso (Functor.congr_obj (hiM_lift.choose C).symm z)) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcM_res ⟨op C⟩)).app z
  let ziso : (p.jM.app ⟨op C⟩).toFunctor.obj z ≅
      up.obj ((L.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩) :=
    (Cat.Hom.toNatIso (eM ⟨op C⟩)).app z ≪≫
      up.mapIso (eqToIso (Functor.congr_obj (hiM.choose C) z) ≪≫
        (inclFibre (F := M₀) C.left C.hom).mapIso (ULiftHom.down.mapIso (atId C ξ)) ≪≫ hL_iso.symm)
  obtain ⟨e_bottom⟩ := lifted_scheme_iso_of_id.{1,1} cL L (zcomp ≪≫ ziso)
  let Q := TauCeti.Stack.twoFiberProduct.{0, 1} (classify C ξ) projection
  obtain ⟨g, hCart, ⟨e_snd⟩⟩ := exists_cartesian_from_lifted_family.{1,1} curve.toBase p.π L
    (classify C ξ) projection p.eU heU cM hcM_equiv
    (equiv C ξ) (hequivEquiv C ξ) e_right e_bottom (hequivOver C ξ)
  -- Step 7: Section compatibility at every marking `i : Fin n` via Yoneda.
  have heval (T : B)
      (y_t : (TauCeti.Stack.twoFiberProduct.{0, 1} (cl C ξ) U₀.2).obj ⟨op T⟩)
      (t : T.left ⟶ curve.total)
      (hval : (arrow (((e C ξ).app ⟨op T⟩).toFunctor.obj y_t)).left = t) :
      ((liftStrongTrans.{1} g).app ⟨op T.left⟩).toFunctor.obj (absolutePoint t) ≅
        (p.eU.app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := U₀.1) T.hom y_t.snd) := by
    let q_t : Q.obj ⟨op T.left⟩ :=
      ⟨((represent C).app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := h C) T.hom y_t.fst),
        SliceExtension.mk (F := U₀.1) T.hom y_t.snd,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (Classical.choice (strictSiso C ξ)) ⟨op T.left⟩)).app
          (SliceExtension.mk (F := h C) T.hom y_t.fst) ≪≫
          eqToIso (strictSObj C ξ T.left T.hom y_t.fst) ≪≫
          (inclFibre (F := M) T.left T.hom).mapIso y_t.iso ≪≫
          (eqToIso (congrArg (fun F => F.obj y_t.snd) (hβProjNatEq T.left T.hom))).symm ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (Classical.choice hstrict) ⟨op T.left⟩)).app
            (SliceExtension.mk (F := U₀.1) T.hom y_t.snd)⟩
    have hEq_qt : ((equiv C ξ).app ⟨op T.left⟩).toFunctor.obj q_t = absolutePoint t := by
      have h1 := hequivAgree C ξ T.left T.hom y_t
      have h2 := hRepresentPoint (Over.mk (curve.toBase ≫ C.hom)) T.left T.hom
        (((e C ξ).app ⟨op T⟩).toFunctor.obj y_t)
      exact h1.trans (h2.trans (congrArg absolutePoint hval))
    exact ((liftStrongTrans.{1} g).app ⟨op T.left⟩).toFunctor.mapIso
        (eqToIso hEq_qt.symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e_snd ⟨op T.left⟩)).app q_t
  refine ⟨g, hCart, ?_, fun i => ?_⟩
  · exact stableMap_curve_chart_value Y n β C hM p η g (cl C ξ) (atId C ξ)
      (fun T x => (arrow (((e C ξ).app ⟨op T⟩).toFunctor.obj x)).left)
      (fun T x => (hCurveMap C T ξ x).2.1) (fun T x t h => ⟨heval T x t h⟩)
  let y := ((mark i).app ⟨op C⟩).toFunctor.obj (((cl C ξ).app ⟨op C⟩).toFunctor.obj (point (𝟙 C)))
  obtain ⟨hy, hval⟩ := hMark C C ξ (𝟙 C) i
  let x_i : (TauCeti.Stack.twoFiberProduct.{0, 1} (cl C ξ) U₀.2).obj ⟨op C⟩ :=
    ⟨point (𝟙 C), y, eqToIso hy.symm⟩
  have hLHS_up : ((liftStrongTrans.{1} ((schemeStackMap (curve.marking i)).vcomp g)).app
        ⟨op C.left⟩).toFunctor.obj (absolutePoint (𝟙 C.left)) ≅
      (p.eU.app ⟨op C.left⟩).toFunctor.obj (SliceExtension.mk (F := U₀.1) C.hom y) := by
    have hmark_id : ((liftStrongTrans.{1} (schemeStackMap (curve.marking i))).app
        ⟨op C.left⟩).toFunctor.obj (absolutePoint (𝟙 C.left)) =
        absolutePoint (curve.marking i) := by
      change ULiftHom.objUp.{1, 1} (ULift.up (Discrete.mk (𝟙 C.left ≫ curve.marking i))) = _
      rw [Category.id_comp]
    refine ((liftStrongTrans.{1} g).app ⟨op C.left⟩).toFunctor.mapIso
        (eqToIso hmark_id) ≪≫ heval C x_i (curve.marking i) (hval.trans (Category.id_comp _))
  exact stableMap_curve_chart_mark Y n β C hM p L η g i z ziso hLHS_up

/-- Given a marked cotangent presentation `p` of `M_{0,n}(Y, β)` and a classifying morphism
`L : schemeStack C.left ⟶ M_{0,n}(Y, β)` corresponding to a stable-map family `η` over `C`,
there is a morphism `g : schemeStack curve.total ⟶ p.U` forming a 2-Cartesian square over `L`
and intertwining every marking `curve.marking i` with `p.σ i`. -/
theorem stableMap_curve_twoCartesian_and_section
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C : Over (Spec (.of ℂ)))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (L : StackInGroupoids.Hom (schemeStack C.left) (stableMapDMRealization Y n β).X)
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op C⟩)
    (hL : letI := degreeStableMapProperty_isClosed Y n β
      Nonempty ((L.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩ ≅
        SliceExtension.mk (F := (degreeStableMapProperty Y n β).fullsubcategory) C.hom η)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let curve := η.obj.of.obj.curve
    ∃ g : StackInGroupoids.Hom (schemeStack curve.total) p.U,
      IsTwoCartesian g (schemeStackMap curve.toBase) p.π L ∧
      ∀ i : Fin n, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C.left).toSchPseudofunctor)
          (G := p.U.toSchPseudofunctor))
        ((schemeStackMap (curve.marking i)).vcomp g) (L.vcomp (p.σ i))) := by
  obtain ⟨g, h, _, hmark⟩ := stableMap_curve_chart_point Y n β C hM p L η hL
  exact ⟨g, h, hmark⟩

end HodgeAtoms.Stack
