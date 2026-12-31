module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open Limits Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The comparison sends an added section to the corresponding point of the family curve, and
pulls the universal target map back to the map of that family. -/
@[blueprint "slice_comparison_curve_and_map"]
theorem sliceComparisonCurveAndMap
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let F := universalTargetMorphism Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
      (atId : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
        ((cl S ξ).app ⟨op S⟩).toFunctor.obj (point (𝟙 S)) ≅ ξ),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let atPoint := fun {R S : B} (b : R ⟶ S) (ξ : M.obj ⟨op S⟩) =>
        (Cat.Hom.toNatIso ((cl S ξ).naturality b.op.toLoc)).app (point (𝟙 S)) ≪≫
          (M.map b.op.toLoc).toFunctor.mapIso (atId S ξ)
      ∀ (e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ))),
        let value := fun {R S : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩) =>
          arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩),
          ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) →
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          let b := arrow x.fst
          let extraSection := yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom)
          let k := (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom
          (value x).left = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left) →
        ∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          let b := arrow x.fst
          ((value x).left ≫ (curve ξ).toBase = b.left) ∧
          (let image := ((F.app ⟨op R⟩).toFunctor.obj x.snd)
           pt (yoneda.obj Y.scheme) (T := R.left) (ULiftHom.objDown image) =
             (value x).left ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom) := by
  intro B M U F h point arrow curve C cl atId P atPoint e value hequiv hval S R ξ x
  set b : R ⟶ S := arrow x.fst with hb
  set extraSection : R.left ⟶ x.snd.fst.obj.of.obj.curve.total :=
    yoneda.preimage (x.snd.snd.val.section_.hom ≫ x.snd.iso.inv.hom.iso.hom.1.left.hom) with hextra
  set k : x.snd.fst.obj.of.obj.curve.total ⟶
      pullback (curve ξ).toBase b.left :=
    (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom with hk
  have hform : (value x).left =
      extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left := hval S R ξ x
  have hsec : extraSection ≫ x.snd.fst.obj.of.obj.curve.toBase = 𝟙 R.left := by
    rw [hextra]
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    have hid := congrArg InducedCategory.Hom.hom x.snd.snd.val.id
    have hw := congrArg InducedCategory.Hom.hom x.snd.iso.inv.hom.iso.hom.1.w
    rw [Category.assoc]
    rw [show x.snd.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map x.snd.fst.obj.of.obj.curve.toBase =
        (MarkedCurveSections.familyOf x.snd.snd.obj).space.hom.hom from hw]
    exact hid
  have hcurve : k ≫ pullback.snd (curve ξ).toBase b.left =
      x.snd.fst.obj.of.obj.curve.toBase := by
    rw [hk]
    exact (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom_comp_toBase
  have hmapcomp : k ≫ (((M.map b.op.toLoc).toFunctor.obj ξ).obj.of.obj.map ≫
        pullback.fst Y.structureMap R.hom) =
      x.snd.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap R.hom := by
    rw [hk]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst Y.structureMap R.hom)
        (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.hom_comp_map)
  have hpull : ((M.map b.op.toLoc).toFunctor.obj ξ).obj.of.obj.map ≫
        pullback.fst Y.structureMap R.hom =
      pullback.fst (curve ξ).toBase b.left ≫ ξ.obj.of.obj.map ≫
        pullback.fst Y.structureMap S.hom := by
    exact MarkedMapPrestack.pull_map_fst (sY := Y.structureMap) (n := n) b ξ.obj
  refine ⟨?_, ?_⟩
  · calc (value x).left ≫ (curve ξ).toBase
        = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left ≫
            (curve ξ).toBase := by rw [hform]; simp only [Category.assoc]
      _ = extraSection ≫ k ≫ pullback.snd (curve ξ).toBase b.left ≫ b.left := by
          rw [pullback.condition]
      _ = (extraSection ≫ k ≫ pullback.snd (curve ξ).toBase b.left) ≫ b.left := by
          simp only [Category.assoc]
      _ = 𝟙 R.left ≫ b.left := by rw [hcurve, hsec]
      _ = b.left := Category.id_comp _
  · show extraSection ≫ x.snd.fst.obj.of.obj.map ≫
        pullback.fst Y.structureMap R.hom =
      (value x).left ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
    calc extraSection ≫ x.snd.fst.obj.of.obj.map ≫
            pullback.fst Y.structureMap R.hom
        = extraSection ≫ k ≫
            (((M.map b.op.toLoc).toFunctor.obj ξ).obj.of.obj.map ≫
              pullback.fst Y.structureMap R.hom) := by rw [← hmapcomp]
      _ = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left ≫
            ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom := by rw [hpull]
      _ = (value x).left ≫ ξ.obj.of.obj.map ≫
            pullback.fst Y.structureMap S.hom := by
          rw [hform]; simp only [Category.assoc]

end HodgeAtoms.Stack
