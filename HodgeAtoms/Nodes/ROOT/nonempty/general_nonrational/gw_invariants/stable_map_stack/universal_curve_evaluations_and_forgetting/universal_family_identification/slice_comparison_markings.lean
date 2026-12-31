module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
public import TauCeti.CategoryTheory.Comma.Over

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

open Limits Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

/-- Under the slice comparison, the graph of each universal marking maps to that marked point
of the family curve. -/
@[blueprint "slice_comparison_markings"]
theorem sliceComparisonMarkings
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let mark := universalSections Y n β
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
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          let b := arrow x.fst
          let extraSection := yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom)
          let k := (x.iso.inv ≫ (atPoint b ξ).hom).down.hom.iso.hom.hom.curve.hom
          (value x).left = extraSection ≫ k ≫ pullback.fst (curve ξ).toBase b.left) →
        ∀ (S R : B) (ξ : M.obj ⟨op S⟩) (b : R ⟶ S) (i : Fin n),
          let y := ((mark i).app ⟨op R⟩).toFunctor.obj
            (((cl S ξ).app ⟨op R⟩).toFunctor.obj (point b))
          ∃ hy : ((U.2.app ⟨op R⟩).toFunctor.obj y) =
              ((cl S ξ).app ⟨op R⟩).toFunctor.obj (point b),
            let x : (P S ξ).obj ⟨op R⟩ := ⟨point b, y, eqToIso hy.symm⟩
            (value x).left = b.left ≫ (curve ξ).marking i := by
  intro B M U mark h point arrow curve C cl atId P atPoint e value hval S R ξ b i y
  set z : M.obj ⟨op R⟩ := ((cl S ξ).app ⟨op R⟩).toFunctor.obj (point b) with hz
  set A : M.obj ⟨op R⟩ := ((U.2.app ⟨op R⟩).toFunctor.obj y) with hA
  have hy : A = z := by
    have hcomp := universalSections_comp_proj Y n β i
    have h := congrArg (fun α => ((α.app ⟨op R⟩).toFunctor.obj z)) hcomp
    exact h
  refine ⟨hy, ?_⟩
  intro x
  have hx := hval S R ξ x
  dsimp only at hx
  have hb : arrow x.fst = b := rfl
  have hextra : yoneda.preimage (x.snd.snd.val.section_.hom ≫
        x.snd.iso.inv.hom.iso.hom.1.left.hom)
      = (curve A).marking i :=
    universalSections_extraSection_eq_marking Y n β i R z
  have hmark : (curve A).marking i ≫
        (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom
      = (curve ((M.map (arrow x.fst).op.toLoc).toFunctor.obj ξ)).marking i :=
    (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.marking_comp_hom i
  have hpull : (curve ((M.map (arrow x.fst).op.toLoc).toFunctor.obj ξ)).marking i ≫
        pullback.fst (curve ξ).toBase (arrow x.fst).left
      = (arrow x.fst).left ≫ (curve ξ).marking i :=
    (curve ξ).pullback_marking_fst (arrow x.fst).left i
  have step2 : yoneda.preimage (x.snd.snd.val.section_.hom ≫
            x.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left
      = (curve A).marking i ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left :=
    congrArg (fun t => t ≫
      (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst (curve ξ).toBase (arrow x.fst).left) hextra
  have step3 : (curve A).marking i ≫
          (x.iso.inv ≫ (atPoint (arrow x.fst) ξ).hom).down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left
      = (curve ((M.map (arrow x.fst).op.toLoc).toFunctor.obj ξ)).marking i ≫
            pullback.fst (curve ξ).toBase (arrow x.fst).left :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pullback.fst (curve ξ).toBase (arrow x.fst).left) hmark)
  have step5 : (arrow x.fst).left ≫ (curve ξ).marking i
      = b.left ≫ (curve ξ).marking i := by rw [hb]
  exact hx.trans (step2.trans (step3.trans (hpull.trans step5)))

end HodgeAtoms.Stack
