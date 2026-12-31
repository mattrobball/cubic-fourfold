module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison_curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison_markings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open Limits Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The universal-family comparison on the complex slice, for any classifying maps: given, for
each stable-map family `ξ` over `S`, a strong transformation `cl S ξ` from `h_S` to the stack
with value `ξ` at the identity point, the 2-pullback of `cl S ξ` and the tautological projection
is equivalent to `h` of the total curve of `ξ`; the pullbacks of the universal target morphism
and of the universal sections are the map and markings of `ξ`, compatibly with base change and
isomorphisms of families. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.slice_comparison"]
theorem universalFamilyIdentification_slice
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
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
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
            pullback.fst (curve ξ).toBase a.left) := by
  intro B M U F mark h absolute absolutePoint absoluteArrow point arrow curve C restrict cl atId
  obtain ⟨e, hCore⟩ := sliceComparisonCoreEquivalence.{0, 0} Y n β cl atId
  refine ⟨e, hCore.1, ?_, ?_, ?_⟩
  · have hMap := sliceComparisonCurveAndMap.{0, 0, 0} Y n β cl atId e hCore.1 hCore.2
    intro S R ξ x
    have hm := hMap S R ξ x
    exact ⟨hm.1, ⟨hCore.2 S R ξ x, hm.2⟩⟩
  · exact sliceComparisonMarkings.{0, 0} Y n β cl atId e hCore.2
  · exact sliceComparisonBaseChange.{0, 0} Y n β cl atId e hCore.2

end HodgeAtoms.Stack
