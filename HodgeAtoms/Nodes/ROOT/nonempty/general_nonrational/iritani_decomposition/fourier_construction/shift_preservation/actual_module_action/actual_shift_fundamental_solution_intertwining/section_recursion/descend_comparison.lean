module
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcHomSheafRefinement
import StacksFrontier.AlgebraicGeometry.Descent.BigHRingSheafSystemDescentIsoMk
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.EffectiveGlueAgreement
public import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalAssembly
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataReindex
import StacksFrontier.CategoryTheory.Sites.Descent.OfRefinement

public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
open Stacks.AlgebraicGeometry
namespace HodgeAtoms

/-- A comparison using the same reference fibre gives a commuting transition square. -/
theorem descentIsoSquare {C : Type 1} [Category.{0} C] {A B L J K H : C}
        (α : A ≅ L) (β : B ≅ J) (γ : A ≅ K) (δ : B ≅ H) (u : L ⟶ J) (v : K ⟶ H)
        {t : L ⟶ K} {s : J ⟶ H} (ht : t = α.inv ≫ γ.hom) (hs : s = β.inv ≫ δ.hom)
        (w : α.hom ≫ u ≫ β.inv = γ.hom ≫ v ≫ δ.inv) :
        u ≫ s = t ≫ v := by
      subst t s
      rw [← cancel_epi α.hom, ← cancel_mono δ.inv]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      exact w

/-- Agreement through a common pullback implies compatibility with canonical descent. -/
theorem moduleDescentComparisonSquare {X Y Z : Scheme.{0}} (f : X ⟶ Y)
    (M N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory)
    (e : pullMod f M.obj ≅ pullMod f N.obj)
    (a b : Z ⟶ X) (c : Z ⟶ Y) (ha : a ≫ f = c) (hb : b ≫ f = c)
    (he : (pullModComp a f c ha M.obj).hom ≫ (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e.hom ≫ (pullModComp a f c ha N.obj).inv =
          (pullModComp b f c hb M.obj).hom ≫ (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e.hom ≫ (pullModComp b f c hb N.obj).inv)
    (i j : PUnit.{2}) :
    let p : ∀ _ : PUnit.{2}, X ⟶ Y := fun _ => f
    let D := canonicalDescentFunctor p
    (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e.hom ≫
      ((D.obj N).obj.hom c (i₁ := i) (i₂ := j) a b ha hb) =
    ((D.obj M).obj.hom c (i₁ := i) (i₂ := j) a b ha hb) ≫
      (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e.hom := by
  intro p D
  exact descentIsoSquare (C := modulePullbackPseudofunctor.obj (.mk (Opposite.op Z))) (pullModComp a f c ha M.obj) (pullModComp a f c ha N.obj)
    (pullModComp b f c hb M.obj) (pullModComp b f c hb N.obj) ((modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e.hom) ((modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e.hom)
    (canonicalDescentFunctor_obj_obj_hom p M c i j a b ha hb)
    (canonicalDescentFunctor_obj_obj_hom p N c i j a b ha hb) he

/-- An isomorphism of two pulled-back quasicoherent sheaves which agrees
on the two projections of the double overlap descends along an fpqc map. -/
theorem descentIsoOfOverlapQcoh {X Y : Scheme.{0}} (f : X ⟶ Y)
    (M N : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory) (e : pullMod f M.obj ≅ pullMod f N.obj)
    (h : let a := Limits.pullback.fst f f
         let b := Limits.pullback.snd f f
         ∀ (c : Limits.pullback f f ⟶ Y) (ha : a ≫ f = c) (hb : b ≫ f = c),
           (pullModComp a f c ha M.obj).hom ≫ (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e.hom ≫ (pullModComp a f c ha N.obj).inv =
           (pullModComp b f c hb M.obj).hom ≫ (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e.hom ≫ (pullModComp b f c hb N.obj).inv) :
    let p : ∀ _ : PUnit.{2}, X ⟶ Y := fun _ => f
    let D := canonicalDescentFunctor p
    Nonempty ((D.obj M).obj ≅ (D.obj N).obj) := by
  intro p D
  let sq := fun (i j : PUnit.{2}) => Stacks.CategoryTheory.Limits.ChosenPullback.ofHasPullback (p i) (p j)
  refine ⟨Stacks.CategoryTheory.Pseudofunctor.DescentData.isoMkOfChosenPullback
    (D₁ := (D.obj M).obj) (D₂ := (D.obj N).obj) sq (fun _ => e) ?_⟩
  intro i j
  exact moduleDescentComparisonSquare f M N e _ _ _ _ _ (h _ _ _) i j

/-- An isomorphism of two pulled-back quasicoherent sheaves which agrees
on the two projections of the double overlap descends along an fpqc map. -/
theorem descentIsoOfPullbackComparison {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Flat f] [Surjective f] [QuasiCompact f] (M N : Y.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] (e : pullMod f M ≅ pullMod f N)
    (h : let a := Limits.pullback.fst f f
         let b := Limits.pullback.snd f f
         ∀ (c : Limits.pullback f f ⟶ Y) (ha : a ≫ f = c) (hb : b ≫ f = c),
           (pullModComp a f c ha M).hom ≫ (modulePullbackPseudofunctor.map a.op.toLoc).toFunctor.map e.hom ≫ (pullModComp a f c ha N).inv =
           (pullModComp b f c hb M).hom ≫ (modulePullbackPseudofunctor.map b.op.toLoc).toFunctor.map e.hom ≫ (pullModComp b f c hb N).inv) :
    Nonempty (M ≅ N) := by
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
  obtain ⟨i⟩ := descentIsoOfOverlapQcoh f A B e h
  let j : D.obj A ≅ D.obj B := ObjectProperty.isoMk _ i
  exact ⟨Q.ι.mapIso (ff.preimageIso j)⟩

end HodgeAtoms
