module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_chart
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

attribute [local instance] BigJFixedMarkedChart.alg

/-- A marked chart identified with the glued curve, retaining the
comparison cells that determine its action over arbitrary tests. -/
structure BigJFixedGluedChart {k : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack Ground)}
    (m : CurveStackModel k q s) (γ : St[D] ⟶ St[B])
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    {A : GWSmoothingAmbient π₀}
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {R : CommRingCat.{0}} {t : St[schemeStack (Spec R)] ⟶ St[Q]}
    (W : BigJFixedMarkedChart A r t)
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A.family.left ≫ g)
    (b : p ≫ γ ≅ ((r ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫
      (show St[A.total.X] ⟶ St[A.base.X] from A.family.left)) ≫ g) where
  F : yoneda.obj W.D ≅ (m.family (fib[γ,⟨op (Spec R)⟩].obj
    (fib[t ≫ p,⟨op (Spec R)⟩].obj ⟨⟨𝟙 _⟩⟩))).space.left.obj
  hF : F.hom ≫ (m.family (fib[γ,⟨op (Spec R)⟩].obj
    (fib[t ≫ p,⟨op (Spec R)⟩].obj ⟨⟨𝟙 _⟩⟩))).space.hom.hom = yoneda.map W.s
  comparison :
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let T := Spec R
    let X := W.D
    let sX := W.s
    let v := (show St[schemeStack X] ⟶ St[schemeStack A.chart.curve] from schemeStackMap W.d) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)
    let χ := W.χ
    let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
    let α := Bicategory.whiskerRightIso W.ζ l ≪≫ (α_ t r l)
    let d := t ≫ p
    let I : St[schemeStack T] ⟶ St[schemeStack T] := schemeStackMap (𝟙 T)
    let S : St[schemeStack X] ⟶ St[schemeStack T] := schemeStackMap sX
      ∃ (ζ : I ≫ d ≅ d) (c : (v ≫ h) ≫ q ≅ S ≫ ((I ≫ d) ≫ γ)),
        (∀ V x, let z := (S.app V).toFunctor.obj x
          cellAt c.hom V x = cellAt y.hom V ((v.app V).toFunctor.obj x) ≫
            (g.app V).toFunctor.map (cellAt χ.hom V x) ≫
            (g.app V).toFunctor.map ((π.app V).toFunctor.map (cellAt α.hom V z)) ≫
            cellAt b.inv V ((t.app V).toFunctor.obj z) ≫
            (γ.app V).toFunctor.map (cellAt ζ.inv V z)) ∧
        (∀ V x z (r : x ⟶ z), ∃ β : (I.app V).toFunctor.obj x ⟶ z,
          ((I ≫ d).app V).toFunctor.map r ≫ cellAt ζ.hom V z = (d.app V).toFunctor.map β) ∧
        let e := Pseudofunctor.StrongTrans.associator S (I ≫ d) γ ≪≫ c.symm
        ∃ V : NodeChartRepresentation m γ d (𝟙 T) sX F.hom,
          V.v = TauCeti.Stack.twoFiberProduct.lift.{1,0} γ q (S ≫ (I ≫ d)) (v ≫ h) e ∧
          HEq V.cell (TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} γ q (S ≫ (I ≫ d)) (v ≫ h) e)
theorem bigJFixed_glued_chart {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {R : CommRingCat.{0}} {t : St[schemeStack (Spec R)] ⟶ St[Q]}
    (W : BigJFixedMarkedChart A r t)
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    {y : h ≫ q ≅ A.family.left ≫ g}
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A.total.X)
      (X' := A.base.X) q g h A.family.left y) :
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let j := r ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)
    let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
    ∀ (o : Cell(D,B;u.vcomp q,γ)) (i : p ≫ u ≅ j ≫ h) (b : p ≫ γ ≅ (j ≫ π) ≫ g),
    (∀ V a, cellAt b.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a)) →
    (∀ V t, let z := fib[N.s,V].obj t
            let w := fib[N.l,V].obj z
            cellAt o.hom V t = w.iso.inv ≫ fib[γ,V].map
              ((N.overL.inv.as.app V).toNatTrans.app z ≫ (N.sectionL.inv.as.app V).toNatTrans.app t)) →
    let z := fib[t ≫ p,⟨op (Spec R)⟩].obj ⟨⟨𝟙 _⟩⟩
    ∃ J : BigJFixedGluedChart m γ W y b,
      yoneda.map (Spec.map (CommRingCat.ofHom W.σ.toRingHom) ≫ W.k) ≫ J.F.hom =
        ((m₁.family (fib[a₁,⟨op (Spec R)⟩].obj z)).marking i₁).hom ≫
          (H.glue (CoGrothendieck.mk (Spec R) z)).left.left.hom := by
  intro π j u o i b hb ho z
  obtain ⟨F,hF,hσ,hc⟩ := bigJFixed_marked_cartesian N H gl A W hy o i b hb ho
  exact ⟨⟨F,hF,hc⟩,hσ⟩
end HodgeAtoms.Stack
