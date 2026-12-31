module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_lifts
import all HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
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
/-- The component families of ordered gluing have the prescribed central degree,
inherit their labels after pullback, and realize every compatible tuple of lifts. -/
theorem bigJFixed_ordered_objects
    (F Y : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (f : F.over ⟶ Y.over) [IsClosedImmersion f.left]
    {n m : ℕ} (u : Fin n ↪ Fin m) (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (k : Fin n → ℕ) (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : Fin n → (T ⟶ T)) :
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
    let _hF := degreeStableMapProperty_isClosed F (m+1) d
    let C : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let a := fun j => (sliceStackMapToScheme (X := C) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d (u j).castSucc)).val
    let D := bigJFixedOrderedMatching (C := OnBase C) (F := Rep(F.over)) B a b
    ∀ (X : FppfSliceStack S) (e : StackOver.Hom (OnBase X) D.1),
    StackInGroupoids.Hom.IsFiberwiseEquiv (X := (OnBase X).X) (Y := D.1.X) e.left →
    let p := sliceMapOfStackOverHom (F := X) (H := C) (cmp e D.2.1)
    let q := fun j => sliceMapOfStackOverHom (F := X)
      (H := (Z j).stack)
      (cmp (cmp (cmp e (D.2.2 j)) (I j).component) (r j))
    let V := Fin.cons (α := fun _ : Fin (n+1) => Over S) F.over (fun _ => Y.over)
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (m+1) (fun j => k j + 1)
    ∀ A : ∀ x : X.val.CoGrothendieck, ∀ j, MarkedMapObject (V j).hom x.base.hom (N j),
    (∀ x, A x 0 = ((Pseudofunctor.CoGrothendieck.map p).obj x).fiber.obj) →
    (∀ x (j : Fin n), A x j.succ = ((Pseudofunctor.CoGrothendieck.map (q j)).obj x).fiber.obj) →
    let point := Over.mk (𝟙 S)
    ∀ tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) (k j+1) → Prop,
    (∀ j y, tag j ((((q j).app ⟨op point⟩).toFunctor.obj y).obj)) →
    (∀ x : X.val.CoGrothendieck, markedMapDescendedDegreeOpen F.structureMap (m+1) x.base (A x 0) d = ⊤) ∧
    (∀ (x : X.val.CoGrothendieck) (v : point ⟶ x.base) (j : Fin n),
      ∃ a, tag j a ∧ Nonempty ((markedMapPull Y.over.hom (k j+1) v).obj (A x j.succ) ≅ a)) ∧
    let R := fun j => sliceMapOfStackOverHom (F := (I j).stack) (H := (Z j).stack)
      (cmp (I j).component (r j))
    ∀ (U : Over S) (H : MarkedMapObject F.over.hom U.hom (m+1))
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
    (degreeStableMapProperty F (m+1) d).prop ⟨op U⟩ H →
    (∀ j, ∃ z, Nonempty ((((R j).app ⟨op U⟩).toFunctor.obj z).obj ≅ M j)) →
    (∀ j, H.of.obj.curve.marking (u j).castSucc ≫ H.of.obj.map ≫ pullback.fst _ _ ≫ f.left =
      (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫ pullback.fst _ _) →
    let J := (Pseudofunctor.CoGrothendieck.ι X.val U).obj
    ∃ x, Nonempty (A (J x) 0 ≅ H) ∧ ∀ j : Fin n, Nonempty (A (J x) j.succ ≅ M j) := by
  intro Z ev i L r c I B b hb hF C a D X e equiv p q V N A ctr arms point tag ht
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [ctr]
    exact degreeStableMapProperty_degree ((Pseudofunctor.CoGrothendieck.map p).obj x).fiber.property
  · intro x v j
    rw [arms]
    let y := (X.val.map v.op.toLoc).toFunctor.obj x.fiber
    let l := (Cat.Hom.toNatIso ((q j).naturality v.op.toLoc)).app x.fiber
    refine ⟨_,ht j y,?_⟩
    have aux {M N : MarkedMapObject Y.over.hom (𝟙 S) (k j+1)} (f : N ⟶ M) :
        Nonempty (M ≅ N) := ⟨(asIso f).symm⟩
    exact aux l.hom.hom
  · intro R U H M hH lift eq J
    obtain ⟨x,hx,hy⟩ := bigJFixed_matching_lifts F Y f u d k β (fun j => (I j).stack)
      b (fun j => cmp (I j).component (r j)) hb X e equiv U ⟨H,hH⟩ M lift eq
    refine ⟨x,?_,?_⟩
    · rw [ctr]
      exact hx
    · intro j
      rw [arms]
      change Nonempty (((((sliceMapOfStackOverHom (F := X) (H := (Z j).stack)
        (cmp (cmp (cmp e (D.2.2 j)) (I j).component) (r j))).app ⟨op U⟩).toFunctor.obj x).obj) ≅ M j)
      rw [Category.assoc (cmp e (D.2.2 j)) (I j).component (r j)]
      exact hy j
end HodgeAtoms
