module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_overlap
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
open HodgeAtoms.DmSquare
theorem bigJFixed_glued_overlap {k : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack Ground)}
    (m : CurveStackModel k q s) (γ : St[D] ⟶ St[B])
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    {A : GWSmoothingAmbient π₀}
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A.family.left ≫ g)
    (b : p ≫ γ ≅ ((r ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫
      (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)) ≫ g)
    {R₁ R₂ : CommRingCat.{0}} {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]}
    {t₂ : St[schemeStack (Spec R₂)] ⟶ St[Q]}
    {W : BigJFixedMarkedChart A r t₁} {U' : BigJFixedMarkedChart A r t₂}
    (J : BigJFixedGluedChart m γ W y b) (K : BigJFixedGluedChart m γ U' y b)
    {S : Scheme.{0}} :
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op S⟩
    let d₁ := t₁ ≫ p
    let d₂ := t₂ ≫ p
    ∀ (x₁ : St[schemeStack W.D].obj V) (x₂ : St[schemeStack U'.D].obj V)
      (y₁ : St[schemeStack (Spec R₁)].obj V) (y₂ : St[schemeStack (Spec R₂)].obj V)
      (r₁ : fib[schemeStackMap W.s,V].obj x₁ ⟶ y₁)
      (r₂ : fib[schemeStackMap U'.s,V].obj x₂ ⟶ y₂)
      (e : fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁) ⟶
        fib[A.chart.toCurve,V].obj (fib[schemeStackMap U'.d,V].obj x₂))
      (f : fib[t₁,V].obj y₁ ⟶ fib[t₂,V].obj y₂),
      cellAt W.χ.hom V x₁ ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap W.a,V].map r₁))) ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt W.ζ.hom V y₁) ≫
          fib[A.inc.left,V].map (fib[r,V].map f)) =
      fib[A.family.left,V].map e ≫ cellAt U'.χ.hom V x₂ ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap U'.a,V].map r₂))) ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt U'.ζ.hom V y₂)) →
      let δ := fib[p,V].map f
      ∃ F : yoneda.obj S ⟶ (m.family (fib[γ,⟨op S⟩].obj (fib[d₁,⟨op S⟩].obj y₁))).space.left.obj,
        F ≫ (m.family (fib[γ,⟨op S⟩].obj (fib[d₁,⟨op S⟩].obj y₁))).space.hom.hom = 𝟙 _ ∧
        yoneda.map x₁.down.as ≫ J.F.hom = F ≫
          HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (γ.vcomp m.b)).map
            ((CoGrothendieck.map d₁).map (nodeChartArrow y₁.down.as))) ∧
        yoneda.map x₂.down.as ≫ K.F.hom = F ≫
          HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (γ.vcomp m.b)).map
            ((CoGrothendieck.ι D.toSchPseudofunctor S).map δ ≫
              (CoGrothendieck.map d₂).map (nodeChartArrow y₂.down.as))) := by
  intro V d₁ d₂ x₁ x₂ y₁ y₂ r₁ r₂ e f he δ
  obtain ⟨ζ,c,hc,hζ,T,hT,hT'⟩ := J.comparison
  obtain ⟨ξ,c',hc',hξ,T',hU,hU'⟩ := K.comparison
  obtain ⟨β,hβ⟩ := hζ V _ _ r₁
  obtain ⟨β',hβ'⟩ := hξ V _ _ r₂
  let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
  let α := Bicategory.whiskerRightIso W.ζ l ≪≫ (α_ t₁ r l)
  let α' := Bicategory.whiskerRightIso U'.ζ l ≪≫ (α_ t₂ r l)
  have H := bigJFixed_test_overlap (y := y) (χ₁ := W.χ) (χ₂ := U'.χ) b
    α ζ hc α' ξ hc' V x₁ x₂ y₁ y₂ r₁ r₂ e f (by
      simp only [α,α',cellAt_trans_hom,cellAt_whiskerRightIso_hom]
      erw [Category.comp_id,Category.comp_id]
      exact he)
  refine bigJFixed_overlap_point m γ d₁ W.s _ c T d₂ U'.s _ c' T' hT hT' hU hU'
    x₁ x₂ y₁ y₂ β β' (fib[h,V].map e) δ ?_
  erw [← hβ,← hβ',Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]
  erw [Functor.map_comp] at H
  exact H
end HodgeAtoms.Stack
