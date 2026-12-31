module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_cell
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

theorem bigJFixed_pointed_curve {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
    {A E P : StackInGroupoids.{0}} {X T : Scheme.{0}} (sX : X ⟶ T)
    {v : St[schemeStack X] ⟶ St[A]} {w : St[schemeStack T] ⟶ St[A]}
    {π : St[A] ⟶ St[E]} {h : St[A] ⟶ St[C]} {g : St[E] ⟶ St[B]}
    {y : h ≫ q ≅ π ≫ g} {χ : v ≫ π ≅ schemeStackMap sX ≫ (w ≫ π)}
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A) (X' := E) q g h π y)
    (hχ : IsTwoCartesianWithCell (F := A) (X := E) (F' := schemeStack X)
      (X' := schemeStack T) π (w ≫ π) v (schemeStackMap sX) χ)
    {t : St[schemeStack T] ⟶ St[P]} {p : St[P] ⟶ St[D]} {j : St[P] ⟶ St[A]}
    (α : w ≅ t ≫ j) (b : p ≫ γ ≅ (j ≫ π) ≫ g)
    (x : (St[schemeStack X]).obj ⟨op T⟩)
    (r : fib[schemeStackMap sX,⟨op T⟩].obj x ⟶ ⟨⟨𝟙 T⟩⟩)
    (η : fib[v,⟨op T⟩].obj x ⟶ fib[w,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩)
    (hη : cellAt χ.hom ⟨op T⟩ x ≫ fib[w ≫ π,⟨op T⟩].map r = fib[π,⟨op T⟩].map η) :
    let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
    ∀ (o : Cell(D,B;u.vcomp q,γ)) (i : p ≫ u ≅ j ≫ h),
    (∀ V a, cellAt b.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a)) →
    (∀ V t, let z := fib[N.s,V].obj t
            let w := fib[N.l,V].obj z
            cellAt o.hom V t = w.iso.inv ≫ fib[γ,V].map
              ((N.overL.inv.as.app V).toNatTrans.app z ≫ (N.sectionL.inv.as.app V).toNatTrans.app t)) →
    let d := t ≫ p
    let z := fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩
    let I : St[schemeStack T] ⟶ St[schemeStack T] := schemeStackMap (𝟙 T)
    let S : St[schemeStack X] ⟶ St[schemeStack T] := schemeStackMap sX
    ∃ (F : yoneda.obj X ≅ (m.family (fib[γ,⟨op T⟩].obj z)).space.left.obj),
      F.hom ≫ (m.family (fib[γ,⟨op T⟩].obj z)).space.hom.hom = yoneda.map sX ∧
      yoneda.map x.down.as ≫ F.hom = ((m₁.family (fib[a₁,⟨op T⟩].obj z)).marking i₁).hom ≫
        (H.glue (CoGrothendieck.mk T z)).left.left.hom ∧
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
          HEq V.cell (TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} γ q (S ≫ (I ≫ d)) (v ≫ h) e) := by
  intro u o i hb ho d z I S
  obtain ⟨ζ,c,hc,hc',hζ,f,β,hf⟩ := bigJFixed_test_point hy hχ α b o i hb ⟨op T⟩ x ⟨⟨𝟙 T⟩⟩ r η hη
  obtain ⟨F,hF,V,hV,he⟩ := bigJFixed_curve_test m γ d sX (v ≫ h) c hc
  refine ⟨F,hF,?_,ζ,c,hc',hζ,V,hV,he⟩
  apply bigJFixed_chart_mark N H gl d sX (v ≫ h) c V hV he x f β
  rw [ho] at hf
  exact hf
end HodgeAtoms.Stack
