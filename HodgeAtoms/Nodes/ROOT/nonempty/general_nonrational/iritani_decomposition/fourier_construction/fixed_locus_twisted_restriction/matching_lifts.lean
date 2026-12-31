module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_object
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
/-- Arm families need only admit lifts up to marked-map isomorphism. -/
theorem bigJFixed_matching_lifts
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
    ∀ (U : Over S) (y : A.val.obj ⟨op U⟩)
      (M : ∀ j, MarkedMapObject Y.over.hom U.hom (k j+1)),
    (∀ j, ∃ z, Nonempty ((((R j).app ⟨op U⟩).toFunctor.obj z).obj ≅ M j)) →
    (∀ j, y.obj.of.obj.curve.marking (u j).castSucc ≫ y.obj.of.obj.map ≫
          Limits.pullback.fst _ _ ≫ f.left =
        (M j).of.obj.curve.marking (Fin.last (k j)) ≫ (M j).of.obj.map ≫
          Limits.pullback.fst _ _) →
    ∃ x : X.val.obj ⟨op U⟩, Nonempty (((p.app ⟨op U⟩).toFunctor.obj x).obj ≅ y.obj) ∧
      ∀ j, Nonempty ((((q j).app ⟨op U⟩).toFunctor.obj x).obj ≅ M j) := by
  intro B b i hY Z ev r hr A a D X e he p q R U y M lifts matchEv
  choose z hz using lifts
  let t := fun j => Classical.choice (hz j)
  obtain ⟨x,⟨hy⟩,hx⟩ := bigJFixed_matching_object F Y f u d k β B₀ b r hr X e he U y z (by
    intro j
    let a := (t j).hom.iso.hom.hom
    refine (matchEv j).trans ?_
    rw [← a.curve.marking_comp_hom, Category.assoc, ← Category.assoc a.curve.hom,
      a.hom_comp_map]
    rfl)
  refine ⟨x, ⟨asIso hy.hom.hom⟩, fun j => ?_⟩
  obtain ⟨v⟩ := hx j
  exact ⟨asIso v.hom.hom ≪≫ t j⟩
end HodgeAtoms
