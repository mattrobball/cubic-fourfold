module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_chart_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_joint_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_origin
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.corner
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_joint_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_coefficient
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

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory
theorem bigJFixed_loop_global_test {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    {y : h ≫ q ≅ A.family.left ≫ g}
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A.total.X)
      (X' := A.base.X) q g h A.family.left y)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) g)
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    (η : p ≅ p)
    (G : RelativeDmCotangentPresentation (p ≫ γ))
    {K : DerivedCategory (DifferentialStackModules Q)} (k₀ : K ⟶ G.cotangentObject hQ hB)
    {S₀ : Scheme.{0}} (f₀ : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S₀ (ULift.{0} (Fin 1))).X.left))
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    (hs : ∀ (R : CommRingCat.{0}) (t : St[schemeStack (Spec R)] ⟶ St[Q]),
      let T := Spec R
      let β := whiskerLeftIso t η.symm
      let d := t.vcomp p
      let ω := (CoGrothendieck.ι D.toSchPseudofunctor T).map
        ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩)
      let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
      let z := ((t.vcomp f₀).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      ∃ r₁ r₂ : Γ(T, ⊤),
        (∀ s : L₀.carrier.val.obj (op (cm(a₁ ≫ m₁.b).obj Z)),
          L₀.carrier.val.map (cm(a₁ ≫ m₁.b).map ω).op s = gammaSmul' L₀ r₁ s) ∧
        (∀ s : M₀.carrier.val.obj (op (cm(a₂ ≫ m₂.b).obj Z)),
          M₀.carrier.val.map (cm(a₂ ≫ m₂.b).map ω).op s = gammaSmul' M₀ r₂ s) ∧
        r₁ * r₂ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ χ)) :
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
    let j := r ≫ l
    let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
    ∀ (o : Cell(D,B;u.vcomp q,γ)) (i : p ≫ u ≅ j ≫ h) (b' : p ≫ γ ≅ (r ≫ l ≫ π) ≫ g),
    (∀ V a, cellAt b'.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a)) →
    (∀ V t, let z := fib[N.s,V].obj t
            let w := fib[N.l,V].obj z
            cellAt o.hom V t = w.iso.inv ≫ fib[γ,V].map
              ((N.overL.inv.as.app V).toNatTrans.app z ≫ (N.sectionL.inv.as.app V).toNatTrans.app t)) →
    ∀ (E : RelativeDmCotangentPresentation (l ≫ π))
      (_hK : (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack).IsLE (-1))
      (B₀ : RelativeDmCotangentPresentation (r ≫ l ≫ π)),
    let σ := derivedUnitAction (Z := Q) (dmMonomialEndo f₀ χ) K
    let HH := DerivedCategory.homologyFunctor (DifferentialStackModules Q) (-1)
    let a := bigJFixed_loop_map hQ hB hB (𝟙 _) ((λ_ (p ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ _).symm) G G
    let f := bigJFixed_loop_map hQ hB A.baseDM.1.isAlgebraicStack g ((λ_ (p ≫ γ)) ≪≫ b') G B₀
    Mono (HH.map f) →
    (∃ x, k₀ ≫ f = x ≫ (RelativeDmCotangentDescent A.nodesDM.1 hQ A.baseDM.1.isAlgebraicStack A.baseDM.1.isAlgebraicStack (l ≫ π) (r ≫ l ≫ π) r (𝟙 _) (ρ_ _).symm E B₀).val) →
    HH.map (k₀ ≫ a) = HH.map (σ ≫ k₀) := by
  intro π l j u o i b' hb' ho E hK B₀ σ HH a f hf hr
  let b : p ≫ γ ≅ (j ≫ π) ≫ g := b' ≪≫ whiskerRightIso (α_ r l π).symm g
  have hb : ∀ V x, cellAt b.hom V x = cellAt o.inv V (fib[p,V].obj x) ≫
      fib[q,V].map (cellAt i.hom V x) ≫ cellAt y.hom V (fib[j,V].obj x) := by
    intro V x
    rw [← hb']
    simp [b,cellAt]
    erw [Category.comp_id]
  have hbi : ∀ V x, cellAt b.inv V x = cellAt b'.inv V x := by
    intro V x
    simp [b,cellAt]
    erw [Category.id_comp]
  obtain ⟨c,e',hc,I,R,t,ht,hcov,W,U₀,O,⟨w⟩⟩ := bigJFixed_smoothing_family (A := A) E hK hQ r
  apply (cancel_mono (HH.map f)).mp
  rw [← HH.map_comp, ← HH.map_comp, Category.assoc, Category.assoc]
  refine bigJFixed_loop_cover hQ _ _ _ _ I R t ht hcov ?_
  intro d x
  obtain ⟨J,⟨I₁⟩⟩ := bigJFixed_glued_basis N H gl A (W d) hL hM hy o i b hb ho
  obtain ⟨ε,hε⟩ := bigJFixed_loop_origin (W d) y e' o η i b hb
  obtain ⟨D',hc',hd⟩ := withCell_paste_components hy hc
  have hl := compositionRepresentableSmooth _ _ (isRepresentableWith_smooth_of_etale A.etale) hg
  obtain ⟨L,hx⟩ := bigJFixed_smooth_joint A (U₀ d) (U₀ d) (𝟙 _) (𝟙 _) q _ _ D' ε hc' hB hl x
  obtain ⟨r₁,r₂,h₁,h₂,h₀⟩ := hs L.T ((schemeStackMap L.E).vcomp (t d))
  have hr₀ := (bigJFixed_loop_joint_coefficient m γ H y b J hL hM I₁ (U₀ d) η ε hd L hε r₁ r₂ h₁ h₂).trans h₀
  refine ⟨L.T,L.E,L.he,hx,bigJFixed_loop_chart_test hQ hB E hK (W d) y (U₀ d) (O d) (w d) η
    (ht d) G B₀ k₀ f₀ χ b' D' hd ε ?_ L hr₀ hr⟩
  intro V x' m'
  simpa only [hbi] using hε V x' m'
end HodgeAtoms.Stack
