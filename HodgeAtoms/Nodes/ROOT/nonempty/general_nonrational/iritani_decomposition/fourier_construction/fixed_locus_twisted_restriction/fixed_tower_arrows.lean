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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_inputs.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_lift_isogeny
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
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
open CategoryTheory.Limits
open scoped Bicategory
set_option cleanup.letToHave false
/-- Ordered matching of actual fixed components has the independent
arrows of the projected stable maps, without any extra action data. -/
theorem bigJFixed_fixed_tower_arrows
    (F Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Fin n → (T ⟶ T)) :
    let Z := fun j =>
      letI := CategoryTheory.Mod.scalarRestriction (ρ j).hom.hom Y.over
      stableMapEquivariantChowStack Y T hT (k j+1) (β j) (𝟙 T)
    ∀ {L : Fin n → StackOver S} {r : ∀ j, StackOver.Hom (L j) (Z j).toStackOver}
      {c : ∀ j, ConnectedComponents (StackPoints (L j).X)}
      (I : ∀ j, FixedComponentLocalizationInclusion (Z j) (r j) (c j)),
    let B := fun j => OnBase (I j).stack
    ∀ b : ∀ j, StackOver.Hom (B j) (Rep(F.over)),
    let _hF := degreeStableMapProperty_isClosed F (m+1) d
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
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let N : Fin (n+1) → ℕ := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        d β
    let Q := fun l => degreeStableMapProperty (W l) (N l) (δ l)
    let _hQQ : ∀ l, (Q l).IsClosedUnderMapObj := fun l =>
      degreeStableMapProperty_isClosed (W l) (N l) (δ l)
    let proj : ∀ l, X.val ⟶ (Q l).fullsubcategory :=
      Fin.cons (α := fun l => X.val ⟶ (Q l).fullsubcategory) p q
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (OnBase X).X) (Y := D.1.X) e.left →
    ∀ (U : Over S) (x y : X.val.obj ⟨op U⟩), Function.Bijective fun h : x ⟶ y =>
      fun i => ((proj i).app ⟨op U⟩).toFunctor.map h := by
  intro Z L r c I B b hF C a D X e p q W N δ Q hQQ proj he U x y
  let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op U.left⟩
  have ee := (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := (OnBase X).X) (Y := D.1.X)
    e.left).mp he U.left
  let ff := fun j => cmp (I j).component (r j)
  have aux {Z : AffineEquivariantDMStack ℂ 1} {L : StackOver S} {r : StackOver.Hom L Z.toStackOver}
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion Z r c)
      (U : Scheme.{0}) :
      Nonempty (((cmp I.component r).left.app ⟨op U⟩).toFunctor.FullyFaithful) := by
    as_aux_lemma =>
    let i := coherentActionUnderlyingMap T I.stack
      (trivialCoherentAction (yonedaGrp.obj T) I.stack.val) Z.stack Z.action I.equivariant
    obtain ⟨faith,full⟩ := isClosedImmersion_fibrewise_fullyFaithful i.left I.closed U
    let F' := (i.left.app ⟨op U⟩).toFunctor
    let G' := ((cmp I.component r).left.app ⟨op U⟩).toFunctor
    let iso : F' ≅ G' := Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp I.overEvaluation ⟨op U⟩)
    exact ⟨(Functor.FullyFaithful.ofFullyFaithful F').ofIso iso⟩
  have hf (j) : Nonempty ((ff j).left.app V).toFunctor.FullyFaithful := aux (I j) U.left
  have disc (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      IsDiscrete (Rep(F.over).X.toSchPseudofunctor.obj V) := by
    change IsDiscrete ((StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj F.over)).toOver.left.toSchPseudofunctor.obj V)
    rw [StackOver.ofAlgSpace_toOver_left]
    exact Pseudofunctor.isDiscrete_ofPresheaf_obj.{1} _ V
  have hh := bigJFixed_tower_arrows X C (fun j => (Z j).stack) B a b ff disc e U
    (Functor.FullyFaithful.ofFullyFaithful _) (fun j => (hf j).some) x y
  let M := fun i => ((proj i).app ⟨op U⟩).toFunctor
  let R := fun i => (M i).obj x ⟶ (M i).obj y
  apply (Function.Bijective.of_comp_iff' (Fin.consEquiv R).symm.bijective _).mp
  let R' := Fin.cons (α := fun _ : Fin (n+1) => FppfSliceStack S) C (fun j => (Z j).stack)
  let q' := fun j => sliceMapOfStackOverHom (F := X) (H := (Z j).stack)
    (cmp (cmp e (D.2.2 j)) (ff j))
  let proj' := Fin.cons (α := fun i => X.val ⟶ (R' i).val) p q'
  let M' := fun i => ((proj' i).app ⟨op U⟩).toFunctor
  let R'' := fun i => (M' i).obj x ⟶ (M' i).obj y
  have eq : q = q' := by
    funext j
    dsimp only [q,q',ff]
    rw [Category.assoc (cmp e (D.2.2 j))]
  change Function.Bijective fun h : x ⟶ y =>
    ((p.app ⟨op U⟩).toFunctor.map h,fun j => ((q j).app ⟨op U⟩).toFunctor.map h)
  rw [eq]
  exact (Fin.consEquiv R'').symm.bijective.comp hh
end HodgeAtoms
