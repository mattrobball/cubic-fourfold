module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_glued_family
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
/-- The mixed marking bases transform along the chart arrows of the base stack
by the normalized scalar of a joint smoothing chart, for a comparison of the two charts
given only on the base stack. -/
theorem bigJFixed_loop_glued {n₁ n₂ k : ℕ} {B C D : StackInGroupoids.{0}}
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
    {R₁ R₂ : CommRingCat.{0}} {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]}
    {t₂ : St[schemeStack (Spec R₂)] ⟶ St[Q]}
    {W : BigJFixedMarkedChart A r t₁} {U' : BigJFixedMarkedChart A r t₂}
    (J : BigJFixedGluedChart m γ W y b) (K : BigJFixedGluedChart m γ U' y b)
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    (I₁ : BigJFixedMarkedBasis (H.glue (CoGrothendieck.mk (Spec R₁)
      (fib[t₁ ≫ p,⟨op (Spec R₁)⟩].obj ⟨⟨𝟙 _⟩⟩))) W J.F hL hM)
    (I₂ : BigJFixedMarkedBasis (H.glue (CoGrothendieck.mk (Spec R₂)
      (fib[t₂ ≫ p,⟨op (Spec R₂)⟩].obj ⟨⟨𝟙 _⟩⟩))) U' K.F hL hM)
    {R O : CommRingCat.{0}} [Algebra R O]
    (f₁ : Spec R ⟶ Spec R₁) (f₂ : Spec R ⟶ Spec R₂) [Etale f₁]
    (β : Cell(schemeStack (Spec R),D;((schemeStackMap f₁).vcomp t₁).vcomp p,
      ((schemeStackMap f₂).vcomp t₂).vcomp p))
    (σ : O →ₐ[R] R) (m₁ : W.B →+* O) (m₂ : U'.B →+* O) (a b' c d' : O)
    [Etale (Spec.map (CommRingCat.ofHom m₁))] :
    let T := Spec R
    let S := Spec O
    let u := Spec.algebraMap R O
    let k₁ := Spec.map (CommRingCat.ofHom m₁) ≫ W.k
    let k₂ := Spec.map (CommRingCat.ofHom m₂) ≫ U'.k
    k₁ ≫ W.s = u ≫ f₁ → k₂ ≫ U'.s = u ≫ f₂ →
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom m₁) =
      f₁ ≫ Spec.map (CommRingCat.ofHom W.σ.toRingHom) →
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.map (CommRingCat.ofHom m₂) =
      f₂ ≫ Spec.map (CommRingCat.ofHom U'.σ.toRingHom) →
    m₂ U'.x = a*m₁ W.x + b'*m₁ W.y → m₂ U'.y = c*m₁ W.x + d'*m₁ W.y →
    σ (a*c) = 0 → σ (b'*d') = 0 →
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op S⟩
    let x₁ : St[schemeStack W.D].obj V := ⟨⟨k₁⟩⟩
    let x₂ : St[schemeStack U'.D].obj V := ⟨⟨k₂⟩⟩
    let y₁ : St[schemeStack (Spec R₁)].obj V := ⟨⟨u ≫ f₁⟩⟩
    let y₂ : St[schemeStack (Spec R₂)].obj V := ⟨⟨u ≫ f₂⟩⟩
    let f := cellAt β.hom V ⟨⟨u⟩⟩
    ∀ e : fib[h,V].obj (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁)) ⟶
        fib[h,V].obj (fib[A.chart.toCurve,V].obj (fib[schemeStackMap U'.d,V].obj x₂)),
      (∀ (r₁ : fib[schemeStackMap W.s,V].obj x₁ ⟶ y₁)
      (r₂ : fib[schemeStackMap U'.s,V].obj x₂ ⟶ y₂),
      (cellAt y.hom V (fib[A.chart.toCurve,V].obj (fib[schemeStackMap W.d,V].obj x₁)) ≫
        fib[g,V].map (cellAt W.χ.hom V x₁ ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap W.a,V].map r₁))) ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt W.ζ.hom V y₁))) ≫
        cellAt b.inv V (fib[t₁,V].obj y₁)) ≫ fib[γ,V].map f =
      fib[q,V].map e ≫
        cellAt y.hom V (fib[A.chart.toCurve,V].obj (fib[schemeStackMap U'.d,V].obj x₂)) ≫
        fib[g,V].map (cellAt U'.χ.hom V x₂ ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap U'.a,V].map r₂))) ≫
          fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt U'.ζ.hom V y₂))) ≫
        cellAt b.inv V (fib[t₂,V].obj y₂)) →
      let d := ((schemeStackMap f₁).vcomp t₁).vcomp p
      let l := (CoGrothendieck.map p).map
        ((CoGrothendieck.map t₁).map (nodeChartArrow (𝟙 T ≫ f₁)))
      let n := (CoGrothendieck.ι D.toSchPseudofunctor T).map
          ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
        (CoGrothendieck.map p).map ((CoGrothendieck.map t₂).map (nodeChartArrow (𝟙 T ≫ f₂)))
      let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
      let L := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
        (L₀.carrier.val.obj (op (cm(X).obj Z)))
      let M' := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
        (M₀.carrier.val.obj (op (cm(Y).obj Z)))
      let a₁ := fun w => id (α := ↥L) (L₀.carrier.val.map (cm(X).map l).op (I₁.ρ w).snd)
      let a₂ := fun w => id (α := ↥L) (L₀.carrier.val.map (cm(X).map n).op (I₂.ρ w).snd)
      let b₁ := fun w => id (α := ↥M') (M₀.carrier.val.map (cm(Y).map l).op (I₁.τ w).snd)
      let b₂ := fun w => id (α := ↥M') (M₀.carrier.val.map (cm(Y).map n).op (I₂.τ w).snd)
      a₂ U'.x ⊗ₜ[R] b₂ U'.y + a₂ U'.y ⊗ₜ[R] b₂ U'.x =
        σ (a*d'+b'*c) • (a₁ W.x ⊗ₜ[R] b₁ W.y + a₁ W.y ⊗ₜ[R] b₁ W.x) := by
  intro T S u k₁ k₂ h₁ h₂ hs hr hx hy hac hbd V x₁ x₂ y₁ y₂ f e he d l n Z L M'
  obtain ⟨G,hG,hl,hm⟩ := bigJFixed_loop_glued_family m γ y b J K f₁ f₂ u β k₁ k₂ h₁ h₂ e he
  have ht : l.base = f₁ := (nodeChartArrow_base _).trans (Category.id_comp _)
  have hu : n.base = f₂ := by
    change 𝟙 T ≫ (nodeChartArrow (𝟙 T ≫ f₂)).base = f₂
    rw [nodeChartArrow_base,Category.id_comp,Category.id_comp]
  rw [yoneda.map_comp,Category.assoc] at hl
  exact bigJFixed_marked_tensor H W U' f₁ f₂ m₁ m₂ σ hs hr a b' c d' hx hy hac hbd
    l n ht hu hL hM G hG J.F K.F hl hm
    I₁.ρ I₁.τ I₂.ρ I₂.τ I₁.hρ I₁.hτ I₂.hρ I₂.hτ I₁.left I₁.right I₂.left I₂.right
end HodgeAtoms.Stack
