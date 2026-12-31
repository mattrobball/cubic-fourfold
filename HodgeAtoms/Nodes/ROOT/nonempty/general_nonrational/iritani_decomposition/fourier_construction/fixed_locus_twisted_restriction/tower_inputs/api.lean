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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_symmetry
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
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
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
/-- Independently reparametrized branches give both matching sections and
pointed symmetries on the actual ordered matching tower. -/
theorem bigJFixed_tower_inputs
    (F Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (f : F.over ⟶ Y.over)
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Fin n → (T ⟶ T)) :
    let A := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      TargetPresheafAction.ofModObj T Y.over
    let Z := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (k j+1) (β j) (𝟙 T)
    let ev := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapMarkedEvaluationOver Y T hT (k j+1) (β j) (𝟙 T) (Fin.last (k j))
    let i := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)
    ∀ {L : Fin n → StackOver S} {r : ∀ j, StackOver.Hom (L j) (Z j).toStackOver}
      {c : ∀ j, ConnectedComponents (StackPoints (L j).X)}
      (I : ∀ j, FixedComponentLocalizationInclusion (Z j) (r j) (c j)),
    let B := fun j => OnBase (I j).stack
    ∀ b : ∀ j, StackOver.Hom (B j) (Rep(F.over)),
    (∀ j (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (B j).X.toSchPseudofunctor.obj V),
      pt(i,V).obj (pt(b j,V).obj z) =
        pt(ev j,V).obj (pt(r j,V).obj (pt((I j).component,V).obj z))) →
    letI := degreeStableMapProperty_isClosed F (m+1) d
    let C : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let a := fun j => (sliceStackMapToScheme (X := C) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d (u j).castSucc)).val
    let D := bigJFixedOrderedMatching (C := OnBase C) (F := Rep(F.over)) B a b
    ∀ (X : FppfSliceStack S) (e : StackOver.Hom (OnBase X) D.1),
    let p := sliceMapOfStackOverHom (F := X) (H := C) (cmp e D.2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := (Z j).stack)
      (cmp (cmp (cmp e (D.2.2 j)) (I j).component) (r j))
    (∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (j : Fin n),
    let M := ((p.app ⟨op U⟩).toFunctor.obj x).obj.of.obj
    let N := (((q j).app ⟨op U⟩).toFunctor.obj x).obj.of.obj
    M.curve.marking (u j).castSucc ≫ M.map ≫ Limits.pullback.fst _ _ ≫ f.left =
      N.curve.marking (Fin.last (k j)) ≫ N.map ≫ Limits.pullback.fst _ _) ∧
    ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (j : Fin n) (g : U ⟶ (T).X),
      let M := (((q j).app ⟨op U⟩).toFunctor.obj x).obj.of.obj
      ∃ σ : M.curve ≅ M.curve, σ.hom.hom ≫ M.map = M.map ≫ ((A j).act U g).hom := by
  intro A Z ev i L r c I B b hb C a D X e p q
  constructor
  · intro U x j
    have e1 : cmp (cmp (cmp e (D.2.2 j)) (I j).component) (r j) =
        cmp (cmp e (D.2.2 j)) (cmp (I j).component (r j)) := Category.assoc ..
    dsimp only [q]
    rw [e1]
    exact bigJFixed_matching_sections F Y f u d k β B b
      (fun j => cmp (I j).component (r j)) hb X e U x j
  · intro U x j g
    let := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
    exact bigJFixed_branch_symmetry 1 Y hT (k j+1) (β j) (I j) X (cmp e (D.2.2 j)) U x g
end HodgeAtoms
