module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_slice_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_eval
public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
attribute [local instance] degreeStableMapProperty_isClosed

/-- A word evaluated on the central projection and the arm projections
is the actual evaluation of the glued map, on every object of the tower. -/
theorem bigJFixed_cap_ordered_eval {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    {n m h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (β : Fin n → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (total : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (X : FppfSliceStack S) (mods : Fin n → ModObj (T).X Y.over) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let k := fun j => (slots (u j)).card
    let C : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let μ := fun j => (sliceStackMapToScheme (X := C) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d j)).val
    let B := fun j => letI := mods j
      stableMapEquivariantChowStack Y T hT (k j+1) (β j) (𝟙 T)
    let ν := fun j i => letI := mods j
      stableMapMarkedEvaluationOver Y T hT (k j+1) (β j) (𝟙 T) i
    let A := stableMapEquivariantChowStack Y T hT (h+1) total (𝟙 T)
    let ev := stableMapMarkedEvaluationOver Y T hT (h+1) total (𝟙 T)
    ∀ (c : StackOver.Hom (OnBase X) (OnBase C))
      (r : ∀ j, StackOver.Hom (OnBase X) (B j).toStackOver)
      (p : StackOver.Hom (OnBase X) A.toStackOver)
      (α : X.val ⟶ A.stack.val)
      (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) (k j+1) → Prop)
      (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom (k j+1) → Prop),
    @Iso _ Pseudofunctor.StrongTrans.homCategory p.left
      (StackOver.ofSliceMap X.property.1 A.stack.property.1 X.property.2 A.stack.property.2 α).left →
    bigJFixed_isOrderedGluing f u σ d β total X
      (sliceMapOfStackOverHom (F := X) (H := C) c)
      (fun j => sliceMapOfStackOverHom (F := X) (H := (B j).stack) (r j)) α tag lift →
    ∀ q : Fin (h+1) → StackOver.Hom (OnBase X) Rep(Y.over),
    (∀ V x, (pt(μ (Fin.last m),V).obj (pt(c,V).obj x)).down.as ≫ f.left =
      (pt(q (Fin.last h),V).obj x).down.as) →
    (∀ a, σ a ∉ Set.range u → ∀ V x,
      (pt(μ (σ a).castSucc,V).obj (pt(c,V).obj x)).down.as ≫ f.left =
        (pt(q a.castSucc,V).obj x).down.as) →
    (∀ j (a : Fin (k j)) V x, (pt(ν j a.castSucc,V).obj (pt(r j,V).obj x)).down.as =
      (pt(q (ord (u j) a).castSucc,V).obj x).down.as) →
    ∀ i V x, (pt(ev i,V).obj (pt(p,V).obj x)).down.as = (pt(q i,V).obj x).down.as := by
  intro slots ord k C μ B ν A ev c r p α tag lift cell glued q last free arm i
  refine bigJFixed_cap_mark_eval Y hT (h+1) total i X α p (q i) cell ?_
  intro U x w y
  have v := bigJFixed_ordered_eval f u σ d β total X _ _ α tag lift glued ⟨U,x⟩
  have cent (l : Fin (m+1)) :
      let z := ((sliceMapOfStackOverHom (F := X) (H := C) c).app ⟨op U⟩).toFunctor.obj x
      z.obj.of.obj.curve.marking l ≫ z.obj.of.obj.map ≫ pullback.fst _ _ ≫ f.left =
        (pt(μ l,⟨op U.left⟩).obj (pt(c,⟨op U.left⟩).obj w)).down.as ≫ f.left := by
    intro z
    have eq := eq_of_heq (bigJFixed_slice_evaluation F (m+1) d l X c U x)
    rw [eq]
    simp only [Category.assoc]
    rfl
  induction i using Fin.lastCases with
  | last => exact v.1.trans ((cent (Fin.last m)).trans (last ⟨op U.left⟩ w))
  | cast a =>
    by_cases ha : σ a ∈ Set.range u
    · obtain ⟨j,hj⟩ := ha
      have hh : a ∈ Set.range (ord (u j)) := by
        rw [show ord (u j) = (slots (u j)).orderEmbOfFin rfl from rfl, Finset.range_orderEmbOfFin]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
      obtain ⟨l,rfl⟩ := hh
      letI := mods j
      exact (v.2.2 j l).trans ((bigJFixed_cap_slice_value Y hT (k j+1) (β j) l.castSucc X
        (r j) U x).trans (arm j l ⟨op U.left⟩ w))
    · exact (v.2.1 a ha).trans ((cent (σ a).castSucc).trans (free a ha ⟨op U.left⟩ w))
end HodgeAtoms
