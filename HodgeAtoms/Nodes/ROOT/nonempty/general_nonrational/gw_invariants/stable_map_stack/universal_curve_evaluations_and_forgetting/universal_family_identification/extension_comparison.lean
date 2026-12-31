module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.coherent_extension

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.map_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.pullback_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open Limits Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The extension of the universal-family comparison to all schemes, for any classifying maps
`cl` and any objectwise equivalences `e` from the slice 2-pullbacks to `h` of the total curves
that lie over the base: the slice extensions of `h_S` are the scheme stacks `h_S`, the projection
and classifying maps extend, and the 2-pullback of the extended maps is equivalent to the scheme
stack of the total curve, agreeing with `e` on the summand of each structure map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison"]
theorem universalFamilyIdentification_extension
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let F := universalTargetMorphism Y n β
    let mark := universalSections Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    let restrict := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
      (M.map b.op.toLoc).toFunctor.obj ξ
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      ∀ (e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ))),
        let value := fun {R S : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩) =>
          arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩), ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) →
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          (value x).left ≫ (curve ξ).toBase = (arrow x.fst).left) →
        (∃ (represent : ∀ S : B, (sliceExtension (h S)).StrongTrans (absolute S.left))
            (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
            (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
              (absolute S.left).StrongTrans (sliceExtension M)),
          let Q := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
            TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection
          (∀ (S : B) (R : Scheme.{0}),
            ((represent S).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
          Nonempty ((sliceExtensionTotalComparison U.1 ⋙
              Pseudofunctor.CoGrothendieck.map U.2) ≅
            (Pseudofunctor.CoGrothendieck.map projection ⋙
              sliceExtensionTotalComparison M)) ∧
          (∀ (S : B) (ξ : M.obj ⟨op S⟩),
            Nonempty ((sliceExtensionTotalComparison (h S) ⋙
                Pseudofunctor.CoGrothendieck.map (cl S ξ)) ≅
              (Pseudofunctor.CoGrothendieck.map ((represent S).vcomp (classify S ξ)) ⋙
                sliceExtensionTotalComparison M))) ∧
          ∃ (representAt : ∀ (S : B) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
                (p : (h S).obj ⟨op (Over.mk g)⟩),
              ((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
                absolutePoint (arrow p).left)
            (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
            (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
              ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
                (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
            (strictUiso : Nonempty (@Iso _
                (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
                  (G := sliceExtension M)) strictU projection))
            (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
              (sliceExtension (h S)).StrongTrans (sliceExtension M))
            (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
                (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
              ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
                SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
            (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
                (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
                  (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ)))
            (equiv : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
                (Q S ξ).StrongTrans (absolute (C ξ).left)),
            let lift := fun (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
                (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩) =>
              (show (Q S ξ).obj ⟨op R⟩ from
                ⟨((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
                  SliceExtension.mk g x.snd,
                  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                      (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
                    (SliceExtension.mk g x.fst) ≪≫
                    eqToIso (strictSObj S ξ R g x.fst) ≪≫
                    (inclFibre (F := M) R g).mapIso x.iso ≪≫
                    (eqToIso (congrArg (fun F => F.obj x.snd) (strictUeq R g))).symm ≪≫
                    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                      (Classical.choice strictUiso) ⟨op R⟩)).app
                      (SliceExtension.mk g x.snd)⟩)
            (∀ (S : B) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
                (p : (h S).obj ⟨op (Over.mk g)⟩),
              ((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
                absolutePoint (arrow p).left) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}),
              ((equiv S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}) (x : (Q S ξ).obj ⟨op R⟩),
              absoluteArrow (((equiv S ξ).app ⟨op R⟩).toFunctor.obj x) ≫
                (curve ξ).toBase = absoluteArrow x.fst) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}) (y : (Q S ξ).obj ⟨op R⟩),
              let g := absoluteArrow y.fst ≫ S.hom
              ∃ x : (P S ξ).obj ⟨op (Over.mk g)⟩, Nonempty (lift S ξ R g x ≅ y)) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
                (x : (P S ξ).obj ⟨op (Over.mk g)⟩),
              ((equiv S ξ).app ⟨op R⟩).toFunctor.obj (lift S ξ R g x) =
                ((represent (C ξ)).app ⟨op R⟩).toFunctor.obj
                  (SliceExtension.mk g (((e S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj x)))) := by
  intro B M U F mark h absolute absolutePoint absoluteArrow point arrow curve C restrict
  intro cl
  intro P
  intro e
  intro value
  intro hEquiv hOver
  classical
  choose represent hRepresentEquiv hRepresentPoint using
    fun S : B => sliceExtensionRepresentableSchemeStack S
  let ρ : (sliceExtension U.1).StrongTrans (sliceExtension U.1) :=
    CategoryTheory.Pseudofunctor.StrongTrans.id _
  have hIdEquiv : ∀ (R : Scheme.{0}), (ρ.app ⟨op R⟩).toFunctor.IsEquivalence := by
    intro R
    change CategoryTheory.Functor.IsEquivalence (𝟭 _)
    infer_instance
  -- `βProj` is the summand-strict model of `U.2`; base-change coherence is the
  -- companion `SummandStrictBaseChange` on that model.
  obtain ⟨projectionExtension, βProj, _hβProjAt, hβProjNatEq, hβProjBC, hηProjMod, hProjectionTotal⟩ :=
    universalFamilyExtensionSummandStrict U.1 M U.2 (sliceExtension U.1)
      ρ hIdEquiv
  let projection := ρ.vcomp projectionExtension
  have hClassifyData : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
      ∃ (classify : (absolute S.left).StrongTrans (sliceExtension M))
        (strictSξ : (sliceExtension (h S)).StrongTrans (sliceExtension M)),
        Nonempty ((sliceExtensionTotalComparison (h S) ⋙
            Pseudofunctor.CoGrothendieck.map (cl S ξ)) ≅
          (Pseudofunctor.CoGrothendieck.map ((represent S).vcomp classify) ⋙
            sliceExtensionTotalComparison M)) ∧
        ∃ hObj : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictSξ.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p)),
        CoherentSummands (cl S ξ) strictSξ hObj ∧
        Nonempty (@Iso _
          (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
            (G := sliceExtension M)) ((represent S).vcomp classify) strictSξ) := by
    intro S ξ
    have hGeneral := extensionWithCoherentSummands (h S) M (cl S ξ) (absolute S.left)
      (represent S) (hRepresentEquiv S)
    obtain ⟨classify, βClass, hβClassAt, hβClassBC, hηClassMod, hComparison⟩ := hGeneral
    exact ⟨classify, βClass, hComparison, hβClassAt, hβClassBC, hηClassMod⟩
  choose classify strictS hClassifyTotal strictSObj strictSBC strictSiso using hClassifyData
  obtain ⟨equiv, hequivEquiv, hequivOver, hequivSurj, hequivAgree⟩ :=
    universalFamilyExtensionPullbackEquivalence Y n β cl e hEquiv hOver
      represent hRepresentEquiv hRepresentPoint projection classify
      βProj hβProjNatEq
      ((pullbackEquivalence_projectionBaseChange_iff Y n β βProj hβProjNatEq).2
        (hβProjBC hβProjNatEq))
      ⟨(Classical.choice hηProjMod).symm⟩ strictS strictSObj strictSBC strictSiso
  refine ⟨represent, projection, classify, ?_, hProjectionTotal, hClassifyTotal,
    hRepresentPoint, βProj, hβProjNatEq, ⟨(Classical.choice hηProjMod).symm⟩, strictS, strictSObj, strictSiso,
    equiv, hRepresentPoint, hequivEquiv, hequivOver, hequivSurj, hequivAgree⟩
  intro S R
  exact hRepresentEquiv S R

end HodgeAtoms.Stack
