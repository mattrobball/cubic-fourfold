module
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcHomSheafRefinement
import StacksFrontier.AlgebraicGeometry.Descent.BigHRingSheafSystemDescentIsoMk
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.EffectiveGlueAgreement
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalAssembly
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataReindex
import StacksFrontier.CategoryTheory.Sites.Descent.OfRefinement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.descend_comparison
public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
open Stacks.AlgebraicGeometry
namespace HodgeAtoms

/-- Agreement through a common pullback implies compatibility with canonical descent. -/
theorem moduleDescentHomSquare {X Y Z : Scheme.{0}} (f : X ⟶ Y)
    (M N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (e : pullMod f M.obj ⟶ pullMod f N.obj)
    (a b : Z ⟶ X) (c : Z ⟶ Y) (ha : a ≫ f = c) (hb : b ≫ f = c)
    (he : (pullModComp a f c ha M.obj).hom ≫ (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e ≫ (pullModComp a f c ha N.obj).inv =
          (pullModComp b f c hb M.obj).hom ≫ (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e ≫ (pullModComp b f c hb N.obj).inv)
    (i j : PUnit.{2}) :
    let p : ∀ _ : PUnit.{2}, X ⟶ Y := fun _ => f
    let D := canonicalDescentFunctor p
    (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e ≫
      ((D.obj N).obj.hom c (i₁ := i) (i₂ := j) a b ha hb) =
    ((D.obj M).obj.hom c (i₁ := i) (i₂ := j) a b ha hb) ≫
      (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e := by
  intro p D
  exact descentIsoSquare (C := modulePullbackPseudofunctor.obj (.mk (Opposite.op Z))) (pullModComp a f c ha M.obj) (pullModComp a f c ha N.obj)
    (pullModComp b f c hb M.obj) (pullModComp b f c hb N.obj) ((modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e) ((modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e)
    (canonicalDescentFunctor_obj_obj_hom p M c i j a b ha hb)
    (canonicalDescentFunctor_obj_obj_hom p N c i j a b ha hb) he

/-- Agreement on the double overlap defines a morphism of descent data
whose component is the given map. -/
theorem descentHomOfOverlapQcoh {X Y : Scheme.{0}} (f : X ⟶ Y)
    (A B : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (e : pullMod f A.obj ⟶ pullMod f B.obj)
    (h : let a := Limits.pullback.fst f f
         let b := Limits.pullback.snd f f
         ∀ (c : Limits.pullback f f ⟶ Y) (ha : a ≫ f = c) (hb : b ≫ f = c),
           (pullModComp a f c ha A.obj).hom ≫ (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e ≫ (pullModComp a f c ha B.obj).inv =
           (pullModComp b f c hb A.obj).hom ≫ (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e ≫ (pullModComp b f c hb B.obj).inv) :
    let p : ∀ _ : PUnit.{2}, X ⟶ Y := fun _ => f
    let D := canonicalDescentFunctor p
    ∃ j : D.obj A ⟶ D.obj B, j.hom.hom PUnit.unit = e := by
  intro p D
  let sq := fun (i j : PUnit.{2}) => Stacks.CategoryTheory.Limits.ChosenPullback.ofHasPullback (p i) (p j)
  let j : D.obj A ⟶ D.obj B := ObjectProperty.homMk {
    hom := fun _ => e
    comm := by
      intro T q i k a b ha hb
      apply Stacks.CategoryTheory.Pseudofunctor.DescentData.comm_of_chosenPullback
        (D₁ := (D.obj A).obj) (D₂ := (D.obj B).obj) sq (fun _ => e) _ q a b ha hb
      intro u v
      exact moduleDescentHomSquare f A B e _ _ _ _ _ (h _ _ _) u v }
  exact ⟨j, rfl⟩

/-- A compatible morphism of pulled-back quasicoherent modules descends,
with its value after pullback specified. -/
theorem descentHomOfPullbackComparison {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [Surjective f] [QuasiCompact f] (M N : Y.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] (e : pullMod f M ⟶ pullMod f N)
    (h : let a := Limits.pullback.fst f f
         let b := Limits.pullback.snd f f
         ∀ (c : Limits.pullback f f ⟶ Y) (ha : a ≫ f = c) (hb : b ≫ f = c),
           (pullModComp a f c ha M).hom ≫ (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e ≫ (pullModComp a f c ha N).inv =
           (pullModComp b f c hb M).hom ≫ (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e ≫ (pullModComp b f c hb N).inv) :
    ∃ m : M ⟶ N, (pullback f).map m = e := by
  let p : ∀ _ : PUnit.{2}, X ⟶ Y := fun _ => f
  let Q := SheafOfModules.isQuasicoherent Y.ringCatSheaf
  let A : Q.FullSubcategory := ⟨M, inferInstanceAs M.IsQuasicoherent⟩
  let B : Q.FullSubcategory := ⟨N, inferInstanceAs N.IsQuasicoherent⟩
  have hp : Presieve.ofArrows (fun _ : PUnit.{2} => X) p ∈ Scheme.fpqcPrecoverage Y := by
    unfold p
    rw [DescentData.ofArrows_const_eq_singleton]
    exact Scheme.Hom.singleton_mem_fpqcPrecoverage f
  obtain ⟨ff⟩ := nonempty_fullyFaithful_canonicalDescentFunctor' p hp
  let D := canonicalDescentFunctor p
  refine (descentHomOfOverlapQcoh f A B e h).elim ?_
  intro j hj
  refine ⟨(ff.preimage j).hom, ?_⟩
  have hmap : D.map (ff.preimage j) = j := ff.map_preimage j
  exact (congrArg (fun k : D.obj A ⟶ D.obj B => k.hom.hom PUnit.unit) hmap).trans hj

end HodgeAtoms
