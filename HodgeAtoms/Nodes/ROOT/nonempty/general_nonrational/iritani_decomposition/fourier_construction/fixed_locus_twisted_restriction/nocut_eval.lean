module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ordered_eval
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

/-- For a central section, the ordinary evaluations compare on the tower
without choosing any arm action or arm projection. -/
theorem Stack.bigJFixed_nocut_eval {Y F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    {m h : ℕ} (u : Fin 0 ↪ Fin m) (σ : Fin h → Fin m)
    (d : IntegralSingularHomology 2 (ComplexPoint F.over))
    (β : Fin 0 → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (total : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (slots (u j)).card
    let C : FppfSliceStack S := ⟨(degreeStableMapProperty F (m+1) d).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F (m+1) d,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F (m+1) d⟩
    let μ := fun j => (sliceStackMapToScheme (X := C) (V := F.over)
      (stableMapSliceMarkedEvaluation F (m+1) d j)).val
    let A := stableMapEquivariantChowStack Y T hT (h+1) total (𝟙 T)
    let ev := stableMapMarkedEvaluationOver Y T hT (h+1) total (𝟙 T)
    ∀ (c : StackOver.Hom (OnBase C) (OnBase C))
      (_hc : c = 𝟙 (OnBase C).toOver)
      (r : ∀ j, C.val ⟶ (degreeStableMapProperty Y (k j+1) (β j)).fullsubcategory)
      (p : StackOver.Hom (OnBase C) A.toStackOver)
      (α : C.val ⟶ A.stack.val)
      (tag : ∀ j, MarkedMapObject Y.over.hom (𝟙 S) (k j+1) → Prop)
      (lift : ∀ (U : Over S) j, MarkedMapObject Y.over.hom U.hom (k j+1) → Prop),
    @Iso _ Pseudofunctor.StrongTrans.homCategory p.left
      (StackOver.ofSliceMap C.property.1 A.stack.property.1 C.property.2 A.stack.property.2 α).left →
    bigJFixed_isOrderedGluing f u σ d β total C
      (sliceMapOfStackOverHom (F := C) (H := C) c)
      r α tag lift →
    ∀ q : Fin (h+1) → StackOver.Hom (OnBase C) Rep(Y.over),
    (∀ V x, (pt(μ (Fin.last m),V).obj x).down.as ≫ f.left =
      (pt(q (Fin.last h),V).obj x).down.as) →
    (∀ a, ∀ V x,
      (pt(μ (σ a).castSucc,V).obj x).down.as ≫ f.left =
        (pt(q a.castSucc,V).obj x).down.as) →
    ∀ i V x, (pt(ev i,V).obj (pt(p,V).obj x)).down.as = (pt(q i,V).obj x).down.as := by
  intro slots k C μ A ev c hc
  subst c
  intro r p α tag lift cell glued q last free
  have hr : r = (fun j => Fin.elim0 j) := funext fun j => Fin.elim0 j
  subst r
  refine bigJFixed_cap_ordered_eval f hT u σ d β total C (fun _ => inferInstance)
    (𝟙 (OnBase C).toOver) (fun j => j.elim0) p α tag lift cell ?_ q last
    (fun a _ => free a) (fun j => j.elim0)
  have same : ∀ r : ∀ j, C.val ⟶ (degreeStableMapProperty Y (k j+1) (β j)).fullsubcategory,
      (fun j => Fin.elim0 j) = r := fun r => funext fun j => j.elim0
  exact (congrArg (fun r => bigJFixed_isOrderedGluing f u σ d β total C _ r α tag lift)
    (same _)).mp glued

end HodgeAtoms
