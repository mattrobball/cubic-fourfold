module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_coefficient_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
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
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x
/-- On one normalized chart with its glued marking basis, if the loop of the base stack given
by a comparison of the chart with itself acts by scalars on the two marked cotangent lines, and
the mixed basis tensor restricted along the loop followed by the chart arrow is a multiple of
its restriction along the chart arrow, then the multiplier is the product of the two scalars. -/
theorem bigJFixed_loop_coefficient {n₁ n₂ k : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack Ground)}
    (m : CurveStackModel k q s) (γ : St[D] ⟶ St[B])
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e₀ : OneNodeMarks i₁ i₂ ≃ Fin k}
    {X : St[D] ⟶ markedCurveStack n₁} {Y : St[D] ⟶ markedCurveStack n₂}
    (H : OneNodeCurveCutGluing i₁ i₂ e₀ X Y (γ ≫ m.b))
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    {A : GWSmoothingAmbient π₀}
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A.family.left ≫ g)
    (b : p ≫ γ ≅ ((r ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫
      (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)) ≫ g)
    {R₁ : CommRingCat.{0}} {t : St[schemeStack (Spec R₁)] ⟶ St[Q]}
    {W : BigJFixedMarkedChart A r t}
    (J : BigJFixedGluedChart m γ W y b)
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    (I : BigJFixedMarkedBasis (H.glue (CoGrothendieck.mk (Spec R₁)
      (fib[t ≫ p,⟨op (Spec R₁)⟩].obj ⟨⟨𝟙 _⟩⟩))) W J.F hL hM)
    {R : CommRingCat.{0}} (f : Spec R ⟶ Spec R₁)
    (β : Cell(schemeStack (Spec R),D;((schemeStackMap f).vcomp t).vcomp p,
      ((schemeStackMap f).vcomp t).vcomp p))
    (r₁ r₂ : Γ(Spec R, ⊤)) (c : R) :
    let T := Spec R
    let d := ((schemeStackMap f).vcomp t).vcomp p
    let l := (CoGrothendieck.map p).map
      ((CoGrothendieck.map t).map (nodeChartArrow (𝟙 T ≫ f)))
    let ω := (CoGrothendieck.ι D.toSchPseudofunctor T).map
      ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩)
    let n := (CoGrothendieck.ι D.toSchPseudofunctor T).map
        ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
      (CoGrothendieck.map p).map ((CoGrothendieck.map t).map (nodeChartArrow (𝟙 T ≫ f)))
    let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
    let L := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op (cm(X).obj Z)))
    let M' := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op (cm(Y).obj Z)))
    let a₁ := fun w => id (α := ↥L) (L₀.carrier.val.map (cm(X).map l).op (I.ρ w).snd)
    let a₂ := fun w => id (α := ↥L) (L₀.carrier.val.map (cm(X).map n).op (I.ρ w).snd)
    let b₁ := fun w => id (α := ↥M') (M₀.carrier.val.map (cm(Y).map l).op (I.τ w).snd)
    let b₂ := fun w => id (α := ↥M') (M₀.carrier.val.map (cm(Y).map n).op (I.τ w).snd)
    (∀ s : L₀.carrier.val.obj (op (cm(X).obj Z)),
      L₀.carrier.val.map (cm(X).map ω).op s = gammaSmul' L₀ r₁ s) →
    (∀ s : M₀.carrier.val.obj (op (cm(Y).obj Z)),
      M₀.carrier.val.map (cm(Y).map ω).op s = gammaSmul' M₀ r₂ s) →
    a₂ W.x ⊗ₜ[R] b₂ W.y + a₂ W.y ⊗ₜ[R] b₂ W.x =
      c • (a₁ W.x ⊗ₜ[R] b₁ W.y + a₁ W.y ⊗ₜ[R] b₁ W.x) →
    (Scheme.ΓSpecIso R).inv.hom c = r₁ * r₂ := by
  intro T d l ω n Z L M' a₁ a₂ b₁ b₂ hω₁ hω₂ hh
  have ht : l.base = f := (nodeChartArrow_base _).trans (Category.id_comp _)
  exact bigJFixed_loop_coefficient_base L₀ M₀ f (cm(X).map l) (cm(X).map n)
    (cm(Y).map l) (cm(Y).map n) ht ht (cm(X).map ω) (cm(Y).map ω)
    (CategoryTheory.Functor.map_comp cm(X) ω l) (CategoryTheory.Functor.map_comp cm(Y) ω l)
    r₁ r₂ hω₁ hω₂ I.E (I.ρ W.x).snd (I.ρ W.y).snd (I.τ W.x).snd (I.τ W.y).snd I.basis c hh
end HodgeAtoms.Stack
