module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_overlap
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
/-- The pointwise comparison of two tests on the glued curves, for an arbitrary arrow
between the two points of the curve and an arbitrary arrow of the base. -/
theorem bigJFixed_loop_glued_test {X₁ T₁ X₂ T₂ A B C D P E : StackInGroupoids.{0}}
    {π : St[A] ⟶ St[B]} {h : St[A] ⟶ St[C]} {q : St[C] ⟶ St[E]} {g : St[B] ⟶ St[E]}
    {y : h ≫ q ≅ π ≫ g} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]} {γ : St[D] ⟶ St[E]}
    (b : p ≫ γ ≅ (j ≫ π) ≫ g)
    {v₁ : St[X₁] ⟶ St[A]} {s₁ : St[X₁] ⟶ St[T₁]} {w₁ : St[T₁] ⟶ St[A]}
    {χ₁ : v₁ ≫ π ≅ s₁ ≫ (w₁ ≫ π)}
    {t₁ : St[T₁] ⟶ St[P]}
    {d₁ : St[T₁] ⟶ St[D]}
    (α₁ : w₁ ≅ t₁ ≫ j) (ζ₁ : d₁ ≅ t₁ ≫ p)
    {c₁ : (v₁ ≫ h) ≫ q ≅ s₁ ≫ (d₁ ≫ γ)}
    (hc₁ : ∀ V x, let z := (s₁.app V).toFunctor.obj x
        cellAt c₁.hom V x = cellAt y.hom V ((v₁.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ₁.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α₁.hom V z)) ≫
          cellAt b.inv V ((t₁.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ₁.inv V z))
    {v₂ : St[X₂] ⟶ St[A]} {s₂ : St[X₂] ⟶ St[T₂]} {w₂ : St[T₂] ⟶ St[A]}
    {χ₂ : v₂ ≫ π ≅ s₂ ≫ (w₂ ≫ π)}
    {t₂ : St[T₂] ⟶ St[P]}
    {d₂ : St[T₂] ⟶ St[D]}
    (α₂ : w₂ ≅ t₂ ≫ j) (ζ₂ : d₂ ≅ t₂ ≫ p)
    {c₂ : (v₂ ≫ h) ≫ q ≅ s₂ ≫ (d₂ ≫ γ)}
    (hc₂ : ∀ V x, let z := (s₂.app V).toFunctor.obj x
        cellAt c₂.hom V x = cellAt y.hom V ((v₂.app V).toFunctor.obj x) ≫
          (g.app V).toFunctor.map (cellAt χ₂.hom V x) ≫
          (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α₂.hom V z)) ≫
          cellAt b.inv V ((t₂.app V).toFunctor.obj z) ≫
          (γ.app V).toFunctor.map (cellAt ζ₂.inv V z))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x₁ : St[X₁].obj V) (x₂ : St[X₂].obj V)
    (z₁ : St[T₁].obj V) (z₂ : St[T₂].obj V)
    (r₁ : (s₁.app V).toFunctor.obj x₁ ⟶ z₁) (r₂ : (s₂.app V).toFunctor.obj x₂ ⟶ z₂)
    (e : (h.app V).toFunctor.obj ((v₁.app V).toFunctor.obj x₁) ⟶
      (h.app V).toFunctor.obj ((v₂.app V).toFunctor.obj x₂))
    (δ : (p.app V).toFunctor.obj ((t₁.app V).toFunctor.obj z₁) ⟶
      (p.app V).toFunctor.obj ((t₂.app V).toFunctor.obj z₂))
    (he : (cellAt y.hom V ((v₁.app V).toFunctor.obj x₁) ≫
        (g.app V).toFunctor.map (cellAt χ₁.hom V x₁ ≫ ((w₁ ≫ π).app V).toFunctor.map r₁ ≫
          (π.app V).toFunctor.map (cellAt α₁.hom V z₁)) ≫
        cellAt b.inv V ((t₁.app V).toFunctor.obj z₁)) ≫ (γ.app V).toFunctor.map δ =
      (q.app V).toFunctor.map e ≫ cellAt y.hom V ((v₂.app V).toFunctor.obj x₂) ≫
        (g.app V).toFunctor.map (cellAt χ₂.hom V x₂ ≫ ((w₂ ≫ π).app V).toFunctor.map r₂ ≫
          (π.app V).toFunctor.map (cellAt α₂.hom V z₂)) ≫
        cellAt b.inv V ((t₂.app V).toFunctor.obj z₂)) :
    cellAt c₁.hom V x₁ ≫ ((d₁ ≫ γ).app V).toFunctor.map r₁ ≫
        (γ.app V).toFunctor.map (cellAt ζ₁.hom V z₁ ≫ δ) =
      (q.app V).toFunctor.map e ≫ cellAt c₂.hom V x₂ ≫
        ((d₂ ≫ γ).app V).toFunctor.map r₂ ≫ (γ.app V).toFunctor.map (cellAt ζ₂.hom V z₂) := by
  have h₁ := bigJFixed_test_collapse α₁ b ζ₁ hc₁ V x₁ z₁ r₁
  have h₂ := bigJFixed_test_collapse α₂ b ζ₂ hc₂ V x₂ z₂ r₂
  erw [Functor.map_comp, ← Category.assoc (((d₁ ≫ γ).app V).toFunctor.map r₁), ← Category.assoc,
    h₁, h₂]
  exact he

/-- The pointwise compatibility of normalized chart comparisons, for an arbitrary arrow of the
base, gives a common point of the glued family. -/
theorem bigJFixed_loop_glued_overlap {k : ℕ} {B C D : StackInGroupoids.{0}}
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
      (e : fib[h,V].obj (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁)) ⟶
        fib[h,V].obj (fib[A.chart.toCurve,V].obj (fib[schemeStackMap U'.d,V].obj x₂)))
      (δ : fib[p,V].obj (fib[t₁,V].obj y₁) ⟶ fib[p,V].obj (fib[t₂,V].obj y₂)),
      (cellAt y.hom V (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁)) ≫
        fib[g,V].map (cellAt W.χ.hom V x₁ ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap W.a,V].map r₁))) ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt W.ζ.hom V y₁))) ≫
        cellAt b.inv V (fib[t₁,V].obj y₁)) ≫ fib[γ,V].map δ =
      fib[q,V].map e ≫
        cellAt y.hom V (fib[A.chart.toCurve,V].obj (fib[schemeStackMap U'.d,V].obj x₂)) ≫
        fib[g,V].map (cellAt U'.χ.hom V x₂ ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap U'.a,V].map r₂))) ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt U'.ζ.hom V y₂))) ≫
        cellAt b.inv V (fib[t₂,V].obj y₂) →
      ∃ F : yoneda.obj S ⟶ (m.family (fib[γ,⟨op S⟩].obj (fib[d₁,⟨op S⟩].obj y₁))).space.left.obj,
        F ≫ (m.family (fib[γ,⟨op S⟩].obj (fib[d₁,⟨op S⟩].obj y₁))).space.hom.hom = 𝟙 _ ∧
        yoneda.map x₁.down.as ≫ J.F.hom = F ≫
          HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (γ.vcomp m.b)).map
            ((CoGrothendieck.map d₁).map (nodeChartArrow y₁.down.as))) ∧
        yoneda.map x₂.down.as ≫ K.F.hom = F ≫
          HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (γ.vcomp m.b)).map
            ((CoGrothendieck.ι D.toSchPseudofunctor S).map δ ≫
              (CoGrothendieck.map d₂).map (nodeChartArrow y₂.down.as))) := by
  intro V d₁ d₂ x₁ x₂ y₁ y₂ r₁ r₂ e δ he
  obtain ⟨ζ,c,hc,hζ,T,hT,hT'⟩ := J.comparison
  obtain ⟨ξ,c',hc',hξ,T',hU,hU'⟩ := K.comparison
  obtain ⟨β,hβ⟩ := hζ V _ _ r₁
  obtain ⟨β',hβ'⟩ := hξ V _ _ r₂
  let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
  let α := Bicategory.whiskerRightIso W.ζ l ≪≫ (α_ t₁ r l)
  let α' := Bicategory.whiskerRightIso U'.ζ l ≪≫ (α_ t₂ r l)
  have H := bigJFixed_loop_glued_test (y := y) (χ₁ := W.χ) (χ₂ := U'.χ) b
    α ζ hc α' ξ hc' V x₁ x₂ y₁ y₂ r₁ r₂ e δ (by
      simp only [α,α',cellAt_trans_hom,cellAt_whiskerRightIso_hom]
      erw [Category.comp_id,Category.comp_id]
      exact he)
  refine bigJFixed_overlap_point m γ d₁ W.s _ c T d₂ U'.s _ c' T' hT hT' hU hU'
    x₁ x₂ y₁ y₂ β β' e δ ?_
  erw [← hβ,← hβ',Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc]
  erw [Functor.map_comp] at H
  exact H
end HodgeAtoms.Stack
