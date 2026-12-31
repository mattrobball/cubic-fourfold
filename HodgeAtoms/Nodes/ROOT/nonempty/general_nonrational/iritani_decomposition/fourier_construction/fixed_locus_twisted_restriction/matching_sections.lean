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
/-- At every occupied slot the matching tower identifies the ambient
evaluation with the central evaluation followed by the fixed inclusion. -/
theorem bigJFixed_matching_sections
    (F Y : SmoothProjectiveComplexVariety)
    (f : F.over ⟶ Y.over)
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (B : Fin n → StackOver S) (b : ∀ j, StackOver.Hom (B j) (Rep(F.over))) :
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
    let p := sliceMapOfStackOverHom (F := X) (H := A) (cmp e D.2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := Z j)
      (cmp (cmp e (D.2.2 j)) (r j))
    ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (j : Fin n),
    let M := ((p.app ⟨op U⟩).toFunctor.obj x).obj.of.obj
    let N := (((q j).app ⟨op U⟩).toFunctor.obj x).obj.of.obj
    M.curve.marking (u j).castSucc ≫ M.map ≫ Limits.pullback.fst _ _ ≫ f.left =
      N.curve.marking (Fin.last (k j)) ≫ N.map ≫ Limits.pullback.fst _ _ := by
  intro i hY Z ev r hr A a D X e p q U x j M N
  let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op U.left⟩
  let w := (inclFibre (F := X.val) U.left U.hom).obj x
  have disc (L : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      IsDiscrete ((Rep(F.over)).toOver.left.toSchPseudofunctor.obj L) := by
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} (yoneda.obj F.scheme) L
  have hp := (bigJFixed_node_product (C := OnBase A) (F := Rep(F.over)) B a b disc V).1
    (pt(e,V).obj w) j
  have h := (congrArg (pt(i,V).obj) hp).trans (hr j V _)
  have l := bigJFixed_slice_evaluation F (m+1) d (u j).castSucc X (cmp e D.2.1) U x
  have r := bigJFixed_slice_evaluation Y (k j+1) (β j) (Fin.last (k j)) X
    (cmp (cmp e (D.2.2 j)) (r j)) U x
  have eq := (congrArg (pt(i,V).obj) (eq_of_heq l).symm).trans (h.trans (eq_of_heq r))
  have t := congrArg (fun z : ULift.{1} (Discrete (U.left ⟶ Y.scheme)) => z.down.as) eq
  dsimp only [i] at t
  rw [StackOver.ofAlgSpaceMap_left] at t
  simpa only [Category.assoc] using (show
    (M.curve.marking (u j).castSucc ≫ M.map ≫ Limits.pullback.fst _ _) ≫ f.left =
      N.curve.marking (Fin.last (k j)) ≫ N.map ≫ Limits.pullback.fst _ _ from t)
end HodgeAtoms
