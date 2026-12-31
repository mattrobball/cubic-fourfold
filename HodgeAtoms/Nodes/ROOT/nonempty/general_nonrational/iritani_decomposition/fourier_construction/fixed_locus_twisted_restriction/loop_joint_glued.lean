module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_joint_test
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
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

/-- On a simultaneous refinement of a marked chart with itself, the inverse
loop acts on the mixed tensor by the normalized smoothing coefficient. -/
theorem bigJFixed_loop_joint_glued {n₁ n₂ k : ℕ} {B C D : StackInGroupoids.{0}}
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
    {R₁ : CommRingCat.{0}} {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]}
    {W : BigJFixedMarkedChart A r t₁}
    (J : BigJFixedGluedChart m γ W y b)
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
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    (U₀ : BigJFixedChartModel A c e W)
    (η : p ≅ p)
    (η₀ : sm(𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion;Spec R₁,A.chart.curve) ≫
      ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h) ≅ sm(𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion;Spec R₁,A.chart.curve) ≫
      ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h))
    {d₀ : ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h) ≫ q ≅
      sm(A.chart.family;A.chart.curve,A.chart.base) ≫ ((show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase) ≫ g)}
    (hd₀ : ∀ V (x : St[schemeStack A.chart.curve].obj V), cellAt d₀.hom V x = cellAt y.hom V (fib[A.chart.toCurve,V].obj x) ≫
      fib[g,V].map (cellAt c.hom V x))
    (L : BigJFixedSmoothJoint A U₀ U₀ (𝟙 _) (𝟙 _) q ((show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase) ≫ g) ((show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫ h) d₀ η₀)
    (compat : ∀ V (x : St[schemeStack (Spec R₁)].obj V)
      (i : fib[schemeStackMap (𝟙 (Spec R₁) ≫ W.a ≫ A.inclusion),V].obj x ⟶
        fib[schemeStackMap A.inclusion,V].obj (fib[schemeStackMap W.a,V].obj x)),
      let α := fib[h,V].map (fib[A.chart.toCurve,V].map i ≫
        cellAt e.inv V (fib[schemeStackMap W.a,V].obj x) ≫ fib[A.inc.left,V].map (cellAt W.ζ.hom V x))
      let z₀ := fib[t₁,V].obj x
      let P := fib[q,V].map α ≫ cellAt y.hom V (fib[A.inc.left,V].obj (fib[r,V].obj z₀)) ≫
        cellAt b.inv V z₀
      P ≫ fib[γ,V].map (cellAt η.inv V z₀) = fib[q,V].map (cellAt η₀.hom V x) ≫ P) :
    letI _alg : Algebra L.T L.V := L.alg
    let R := L.T
    let T := Spec R
    let f₁ := L.E
    let β := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (sm(L.E;Spec L.T,Spec R₁) ≫ t₁) η.symm
    let σ := L.τ
    let a := L.a
    let b' := L.b
    let c := L.c₀
    let d' := L.d
    let d := ((schemeStackMap f₁).vcomp t₁).vcomp p
    let l := (CoGrothendieck.map p).map
        ((CoGrothendieck.map t₁).map (nodeChartArrow (𝟙 T ≫ f₁)))
    let n := (CoGrothendieck.ι D.toSchPseudofunctor T).map
          ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩) ≫
        (CoGrothendieck.map p).map ((CoGrothendieck.map t₁).map (nodeChartArrow (𝟙 T ≫ f₁)))
    let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
    let L := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
        (L₀.carrier.val.obj (op (cm(X).obj Z)))
    let M' := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
        (M₀.carrier.val.obj (op (cm(Y).obj Z)))
    let a₁ := fun w => id (α := ↥L) (L₀.carrier.val.map (cm(X).map l).op (I₁.ρ w).snd)
    let a₂ := fun w => id (α := ↥L) (L₀.carrier.val.map (cm(X).map n).op (I₁.ρ w).snd)
    let b₁ := fun w => id (α := ↥M') (M₀.carrier.val.map (cm(Y).map l).op (I₁.τ w).snd)
    let b₂ := fun w => id (α := ↥M') (M₀.carrier.val.map (cm(Y).map n).op (I₁.τ w).snd)
    a₂ W.x ⊗ₜ[R] b₂ W.y + a₂ W.y ⊗ₜ[R] b₂ W.x =
        σ (a*d'+b'*c) • (a₁ W.x ⊗ₜ[R] b₁ W.y + a₁ W.y ⊗ₜ[R] b₁ W.x) := by
  let := L.alg
  have := L.he
  have := L.em₁
  obtain ⟨u,hu⟩ := bigJFixed_loop_joint_test γ y b U₀ η η₀ hd₀ L compat
  exact bigJFixed_loop_glued m γ H y b J J hL hM I₁ I₁ L.E L.E
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (sm(L.E;Spec L.T,Spec R₁) ≫ t₁) η.symm)
    L.τ L.m₁ L.m₂ L.a L.b L.c₀ L.d
    (by simpa only [Category.comp_id] using L.hs₁)
    (by simpa only [Category.comp_id] using L.hs₂)
    (by simpa only [Category.comp_id] using L.hσ₁)
    (by simpa only [Category.comp_id] using L.hσ₂)
    L.hx L.hy L.hac L.hbd u hu
end HodgeAtoms.Stack
