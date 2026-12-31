module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_product
public import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_stack_map_to_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
public noncomputable section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

set_option backward.isDefEq.respectTransparency false
private theorem matchingIncl (X A : FppfSliceStack S)
    (p : StackOver.Hom (OnBase X) (OnBase A)) (U : Over S) (x : X.val.obj ⟨op U⟩) :
    pt(p,⟨op U.left⟩).obj ((inclFibre (F := X.val) U.left U.hom).obj x) =
    (inclFibre (F := A.val) U.left U.hom).obj
      (((sliceMapOfStackOverHom (F := X) (H := A) p).app ⟨op U⟩).toFunctor.obj x) := by
  rw [← sliceMapExtension_app (F := X) (H := A) p U.left]
  exact Functor.congr_obj (sliceMap_inclFibre_eq
    (sliceMapOfStackOverHom (F := X) (H := A) p) U.left U.hom) x

/-- Compatible central and arm sections lift to the ordered matching stack. -/
theorem bigJFixed_matching_object
    (F Y : SmoothProjectiveComplexVariety)
    (f : F.over ⟶ Y.over) [Mono f.left]
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (B₀ : Fin n → FppfSliceStack S) :
    let B := fun j => OnBase (B₀ j)
    ∀ (b : ∀ j, StackOver.Hom (B j) (Rep(F.over))),
    let i := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)
    let _hY : ∀ j, (degreeStableMapProperty Y (k j+1) (β j)).IsClosedUnderMapObj :=
      fun j => degreeStableMapProperty_isClosed Y (k j+1) (β j)
    let Z : Fin n → FppfSliceStack S := fun j =>
      ⟨(degreeStableMapProperty Y (k j+1) (β j)).fullsubcategory,
       HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (k j+1) (β j),
       HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (k j+1) (β j)⟩
    let ev := fun j => (sliceStackMapToScheme (X := Z j) (V := Y.over)
      (stableMapSliceMarkedEvaluation Y (k j+1) (β j) (Fin.last (k j)))).val
    ∀ (r : ∀ j, StackOver.Hom (B j) (OnBase (Z j))),
    (∀ j (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (B j).X.toSchPseudofunctor.obj V),
      pt(i,V).obj (pt(b j,V).obj z) = pt(ev j,V).obj (pt(r j,V).obj z)) →
    letI := degreeStableMapProperty_isClosed F (m+1) d
    let A : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let a := fun j => (sliceStackMapToScheme (X := A) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d (u j).castSucc)).val
    let D := bigJFixedOrderedMatching (C := OnBase A) (F := Rep(F.over)) B a b
    ∀ (X : FppfSliceStack S) (e : StackOver.Hom (OnBase X) D.1),
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (OnBase X).X) (Y := D.1.X) e.left →
    let p := sliceMapOfStackOverHom (F := X) (H := A) (cmp e D.2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := Z j)
      (cmp (cmp e (D.2.2 j)) (r j))
    let R := fun j => sliceMapOfStackOverHom (F := B₀ j) (H := Z j) (r j)
    ∀ (U : Over S) (y : A.val.obj ⟨op U⟩) (z : ∀ j, (B₀ j).val.obj ⟨op U⟩),
    (∀ j, let M := y.obj.of.obj
          let N := (((R j).app ⟨op U⟩).toFunctor.obj (z j)).obj.of.obj
          M.curve.marking (u j).castSucc ≫ M.map ≫ Limits.pullback.fst _ _ ≫ f.left =
            N.curve.marking (Fin.last (k j)) ≫ N.map ≫ Limits.pullback.fst _ _) →
    ∃ x : X.val.obj ⟨op U⟩, Nonempty ((p.app ⟨op U⟩).toFunctor.obj x ≅ y) ∧
      ∀ j, Nonempty (((q j).app ⟨op U⟩).toFunctor.obj x ≅
        ((R j).app ⟨op U⟩).toFunctor.obj (z j)) := by
  intro B b i hY Z ev r hr A a D X e he p q R U y z matchEv
  let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op U.left⟩
  let Y₀ := (inclFibre (F := A.val) U.left U.hom).obj y
  let Z₀ := fun j => (inclFibre (F := (B₀ j).val) U.left U.hom).obj (z j)
  have disc (L : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      IsDiscrete ((Rep(F.over)).toOver.left.toSchPseudofunctor.obj L) := by
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj F.scheme) L
  obtain ⟨t,⟨ht,hz⟩,_⟩ := (bigJFixed_node_product (C := OnBase A)
    (F := Rep(F.over)) B a b disc V).2.1 Y₀ Z₀ (by
      intro j
      have l := (sliceStackMapToScheme (X := A) (V := F.over)
        (stableMapSliceMarkedEvaluation F (m+1) d (u j).castSucc)).property U y
      have h := bigJFixed_slice_evaluation Y (k j+1) (β j) (Fin.last (k j))
        (B₀ j) (r j) U (z j)
      have eq := (hr j V (Z₀ j)).trans (eq_of_heq h)
      refine (eq_of_heq l).trans ?_
      apply ULift.ext
      apply Discrete.ext
      apply (cancel_mono f.left).mp
      have hh := congrArg (fun v : ULift.{1} (Discrete (U.left ⟶ Y.scheme)) => v.down.as) eq
      dsimp only [i] at hh
      rw [StackOver.ofAlgSpaceMap_left] at hh
      rw [stableMapSliceMarkedEvaluation_obj, degreeEvaluationOver_left]
      simp only [Category.assoc]
      exact (matchEv j).trans hh.symm)
  let : pt(e,V).IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := (OnBase X).X)
      (Y := D.1.X) e.left).mp he U.left
  obtain ⟨g,x,hx⟩ := exists_inclFibre_obj_eq (F := X.val) (V := U.left)
    (pt(e,V).objPreimage t)
  have h : pt(e,V).obj ((inclFibre (F := X.val) U.left g).obj x) ≅ t :=
    (pt(e,V).mapIso (eqToIso hx)) ≪≫ pt(e,V).objObjPreimageIso t
  have h₀ := pt(D.2.1,V).mapIso h ≪≫ eqToIso ht
  have hg : g = U.hom := eq_of_inclFibre_iso
    ((eqToIso (matchingIncl X A (cmp e D.2.1) (Over.mk g) x)).symm ≪≫ h₀)
  subst g
  refine ⟨x, ⟨(inclFibre (F := A.val) U.left U.hom).preimageIso
    ((eqToIso (matchingIncl X A (cmp e D.2.1) U x)).symm ≪≫ h₀)⟩, fun j => ?_⟩
  exact ⟨(inclFibre (F := (Z j).val) U.left U.hom).preimageIso
    ((eqToIso (matchingIncl X (Z j) (cmp (cmp e (D.2.2 j)) (r j)) U x)).symm ≪≫
      pt(r j,V).mapIso (pt(D.2.2 j,V).mapIso h ≪≫ eqToIso (hz j)) ≪≫
      eqToIso (matchingIncl (B₀ j) (Z j) (r j) U (z j)))⟩
end HodgeAtoms
