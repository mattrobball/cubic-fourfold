module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.classifying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison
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
/-- The fibre of the tautological curve at a stable map is its represented marked curve.
On the complex slice the comparison transports the universal prestable curve's extra section
through the two comma isomorphisms and projects from the pulled-back source curve.
A base morphism `a` together with an isomorphism to the restriction along `a` covers both base
change and isomorphisms of families over one base. The comparison squares are stated on
points because the represented stacks have discrete fibres. On all schemes the slice
extensions of the two relative representables identify with the actual scheme stacks by
forgetting the structure map. A point with underlying arrow `b : R ⟶ S` belongs to the
summand of the extension with structure map `b ≫ S.hom`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification"]
theorem universalFamilyIdentification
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
    ∃ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∃ e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ)),
        let value := fun {R S : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩) =>
          arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩), ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          let b := arrow x.fst
          let extraSection := yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom)
          let k := (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom
          ((value x).left ≫ (curve ξ).toBase = b.left) ∧
          ((value x).left = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left) ∧
          (let image := ((F.app ⟨op R⟩).toFunctor.obj x.snd)
           pt (yoneda.obj Y.scheme) (T := R.left) (ULiftHom.objDown image) =
             (value x).left ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)) ∧
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (b : R ⟶ S) (i : Fin n),
          let y := ((mark i).app ⟨op R⟩).toFunctor.obj
            (((cl S ξ).app ⟨op R⟩).toFunctor.obj (point b))
          ∃ hy : ((U.2.app ⟨op R⟩).toFunctor.obj y) =
              ((cl S ξ).app ⟨op R⟩).toFunctor.obj (point b),
            let x : (P S ξ).obj ⟨op R⟩ := ⟨point b, y, eqToIso hy.symm⟩
            (value x).left = b.left ≫ (curve ξ).marking i) ∧
        (∀ (S T : B) (a : T ⟶ S) (ξ : M.obj ⟨op S⟩) (η : M.obj ⟨op T⟩)
            (φ : η ≅ restrict a ξ) (R : B) (x : (P T η).obj ⟨op R⟩),
          let b := arrow x.fst
          let compare := atPoint b η ≪≫ (M.map b.op.toLoc).toFunctor.mapIso φ ≪≫
            (Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ ≪≫
              (atPoint (b ≫ a) ξ).symm
          let x' : (P S ξ).obj ⟨op R⟩ := ⟨point (b ≫ a), x.snd, compare.symm ≪≫ x.iso⟩
          (value x').left = (value x).left ≫ φ.hom.down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase a.left) ∧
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
  choose cl hcl using fun (S : B) (ξ : M.obj ⟨op S⟩) =>
    exists_classifying_strongTrans.{1, 0, 1, 0} M S ξ
  let atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
      ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ := fun S ξ => (hcl S ξ).some
  have h2 := universalFamilyIdentification_slice.{0, 0, 0, 0, 0} Y n β cl atId
  have h3 := universalFamilyIdentification_extension.{0, 0, 0, 0} Y n β cl
  refine ⟨cl, atId, ?_⟩
  obtain ⟨e, hEq, hA, hC, hD⟩ := h2
  refine ⟨e, hEq, hA, hC, hD, ?_⟩
  exact h3 e hEq (fun S R ξ x => (hA S R ξ x).1)

end HodgeAtoms.Stack
