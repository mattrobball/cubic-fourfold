module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
public import TauCeti.CategoryTheory.Comma.Over

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open Limits Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The comparison is compatible with changing the base and identifying a family with the
restriction of another family. -/
@[blueprint "slice_comparison_base_change"]
theorem sliceComparisonBaseChange
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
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
      ∀ (e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ))),
        let value := fun {R S : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩) =>
          arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          let b := arrow x.fst
          let extraSection := yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom)
          let k := (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom
          (value x).left = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left) →
        ∀ (S T : B) (a : T ⟶ S) (ξ : M.obj ⟨op S⟩) (η : M.obj ⟨op T⟩)
            (φ : η ≅ restrict a ξ) (R : B) (x : (P T η).obj ⟨op R⟩),
          let b := arrow x.fst
          let compare := atPoint b η ≪≫ (M.map b.op.toLoc).toFunctor.mapIso φ ≪≫
            (Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ ≪≫
              (atPoint (b ≫ a) ξ).symm
          let x' : (P S ξ).obj ⟨op R⟩ := ⟨point (b ≫ a), x.snd, compare.symm ≪≫ x.iso⟩
          (value x').left = (value x).left ≫ φ.hom.down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase a.left := by
  intro B M U h point arrow curve C restrict cl atId P atPoint e value hval S T a ξ η φ R x b compare x'
  have hcompare : compare = atPoint b η ≪≫ (M.map b.op.toLoc).toFunctor.mapIso φ ≪≫
      (Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ ≪≫
      (atPoint (b ≫ a) ξ).symm := rfl
  have hx := hval T R η x
  have hx' := hval S R ξ x'
  dsimp only at hx hx'
  have hx2 : (value x).left =
      yoneda.preimage (x.snd.snd.val.section_.hom ≫
        x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
      (x.iso.inv ≫ (atPoint b η).hom).down.hom.iso.hom.hom.curve.hom ≫
      pullback.fst (curve η).toBase b.left := hx
  have hx'2 : (value x').left =
      yoneda.preimage (x.snd.snd.val.section_.hom ≫
        x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
      ((compare.symm ≪≫ x.iso).inv ≫ (atPoint (b ≫ a) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
      pullback.fst (curve ξ).toBase (b.left ≫ a.left) := hx'
  rw [hx'2, hx2]
  simp only [Iso.trans_inv, Iso.symm_inv]
  rw [hcompare]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hs_outer :
      ((x.iso.inv ≫ (atPoint b η).hom ≫
        ((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
        ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom.iso.hom.hom.curve.hom) =
      x.iso.inv.down.hom.iso.hom.hom.curve.hom ≫
        ((atPoint b η).hom ≫
          ((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
          ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom.iso.hom.hom.curve.hom :=
    MarkedMapPrestack.crv_comp x.iso.inv.down.hom
      ((atPoint b η).hom ≫
        ((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
        ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom
  have hs_mid :
      (((atPoint b η).hom ≫
        ((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
        ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom.iso.hom.hom.curve.hom) =
      (atPoint b η).hom.down.hom.iso.hom.hom.curve.hom ≫
        (((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
          ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom.iso.hom.hom.curve.hom :=
    MarkedMapPrestack.crv_comp (atPoint b η).hom.down.hom
      (((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
        ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom
  have hs_last :
      ((((M.map b.op.toLoc).toFunctor.mapIso φ).hom ≫
        ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom).down.hom.iso.hom.hom.curve.hom) =
      ((M.map b.op.toLoc).toFunctor.mapIso φ).hom.down.hom.iso.hom.hom.curve.hom ≫
        ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom.down.hom.iso.hom.hom.curve.hom :=
    MarkedMapPrestack.crv_comp
      ((M.map b.op.toLoc).toFunctor.mapIso φ).hom.down.hom
      ((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom.down.hom
  have hs1 :
      ((x.iso.inv ≫ (atPoint b η).hom).down.hom.iso.hom.hom.curve.hom) =
      x.iso.inv.down.hom.iso.hom.hom.curve.hom ≫
        (atPoint b η).hom.down.hom.iso.hom.hom.curve.hom :=
    MarkedMapPrestack.crv_comp x.iso.inv.down.hom (atPoint b η).hom.down.hom
  have hB :
      (((M.map b.op.toLoc).toFunctor.mapIso φ).hom.down.hom.iso.hom.hom.curve.hom) =
      pullback.map (curve η).toBase b.left (pullback.snd (curve ξ).toBase a.left) b.left
        φ.hom.down.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id]
          exact (φ.hom.down.hom.iso.hom.hom.curve.hom_comp_toBase).symm)
        (by simp) :=
    MarkedMapPrestack.pull_map_curve b φ.hom.down.hom
  have hC :
      (((Cat.Hom.toNatIso (M.mapComp a.op.toLoc b.op.toLoc)).symm.app ξ).hom.down.hom.iso.hom.hom.curve.hom) =
      (pullbackLeftPullbackSndIso (curve ξ).toBase a.left b.left).hom :=
    MarkedMapPrestack.pullComp_inv_curve a b ξ.obj
  rw [hs_outer, hs_mid, hs_last, hB, hC, hs1]
  simp only [Category.assoc]
  erw [pullbackLeftPullbackSndIso_hom_fst]
  simp only [pullback.map, pullback.lift_fst_assoc, Category.assoc]

end HodgeAtoms.Stack
