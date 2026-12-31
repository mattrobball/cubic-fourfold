module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_basis
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Pulling the node comparison to an arbitrary test gives a single base cell
and compatible mixed bases on every chart of the test. -/
theorem bigJFixed_glued_cells {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    (A : GWSmoothingAmbient π₀)
    {P : StackInGroupoids.{0}} (n : St[P] ⟶ St[A.nodes.X]) (p : St[P] ⟶ St[D])
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    {y : h ≫ q ≅ A.family.left ≫ g}
    (x : p ≫ ((N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)) ≅
      (n ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫ h)
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A.total.X)
      (X' := A.base.X) q g h A.family.left y)
    {Q : StackInGroupoids.{0}} (z : St[Q] ⟶ St[P])
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    {I : Type*} (R : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (R i))) Q)
    (W : ∀ i, BigJFixedMarkedChart A (z ≫ n) (t i)) :
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let j := (z ≫ n) ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)
    ∃ (b : (z ≫ p) ≫ γ ≅ (j ≫ π) ≫ g) (C₀ : ∀ i, BigJFixedGluedChart m γ (W i) y b),
      Nonempty (∀ i, BigJFixedMarkedBasis (H.glue (CoGrothendieck.mk (Spec (R i))
        (fib[(t i).vcomp (z ≫ p),⟨op (Spec (R i))⟩].obj ⟨⟨𝟙 _⟩⟩))) (W i) (C₀ i).F hL hM) := by
  intro π j
  let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
  let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
  let i : (z ≫ p) ≫ u ≅ j ≫ h := (α_ z p u) ≪≫ Bicategory.whiskerLeftIso z x ≪≫
    (α_ z (n ≫ l) h).symm ≪≫ Bicategory.whiskerRightIso (α_ z n l).symm h
  obtain ⟨o,ho⟩ := bigJFixed_node_cell N
  let b : (z ≫ p) ≫ γ ≅ (j ≫ π) ≫ g :=
    Bicategory.whiskerLeftIso (z ≫ p) o.symm ≪≫ (α_ (z ≫ p) u q).symm ≪≫
      Bicategory.whiskerRightIso i q ≪≫ (α_ j h q) ≪≫
      Bicategory.whiskerLeftIso j y ≪≫ (α_ j π g).symm
  have hb : ∀ V a, cellAt b.hom V a = cellAt o.inv V (((z ≫ p).app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a) := by
    intro V a
    simp [b,cellAt]
    erw [Category.id_comp,Category.comp_id]
  have H₀ := fun k => bigJFixed_glued_basis N H gl A (W k) hL hM hy o i b hb ho
  exact ⟨b, fun k => (H₀ k).choose, ⟨fun k => (H₀ k).choose_spec.some⟩⟩
end HodgeAtoms.Stack
