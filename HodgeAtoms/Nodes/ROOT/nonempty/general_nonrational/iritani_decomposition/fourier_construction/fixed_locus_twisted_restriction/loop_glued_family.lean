module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_glued_overlap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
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
/-- Compatible pointed chart projections factor through the glued curve on the base of the
overlap, for a comparison of the two charts given only on the base stack. -/
theorem bigJFixed_loop_glued_family {k : ℕ} {B C D : StackInGroupoids.{0}}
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
    {S T : Scheme.{0}} (f₁ : T ⟶ Spec R₁) (f₂ : T ⟶ Spec R₂) (u : S ⟶ T)
    (β : Cell(schemeStack T,D;((schemeStackMap f₁).vcomp t₁).vcomp p,
      ((schemeStackMap f₂).vcomp t₂).vcomp p))
    (k₁ : S ⟶ W.D) (k₂ : S ⟶ U'.D)
    (h₁ : k₁ ≫ W.s = u ≫ f₁) (h₂ : k₂ ≫ U'.s = u ≫ f₂) :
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
      let P := CoGrothendieck.map (γ.vcomp m.b)
      ∃ G : yoneda.obj S ⟶ (familyOf (P.obj Z).fiber).space.left.obj,
        G ≫ (familyOf (P.obj Z).fiber).space.hom.hom = yoneda.map u ∧
        yoneda.map k₁ ≫ J.F.hom = G ≫ HodgeAtoms.markedCurveTotalMap (P.map l) ∧
        yoneda.map k₂ ≫ K.F.hom = G ≫ HodgeAtoms.markedCurveTotalMap (P.map n) := by
  intro V x₁ x₂ y₁ y₂ f e he d l n Z P
  let r₁ : fib[schemeStackMap W.s,V].obj x₁ ⟶ y₁ := eqToHom (congrArg (fun a : S ⟶ Spec R₁ =>
    (⟨⟨a⟩⟩ : St[schemeStack (Spec R₁)].obj V)) h₁)
  let r₂ : fib[schemeStackMap U'.s,V].obj x₂ ⟶ y₂ := eqToHom (congrArg (fun a : S ⟶ Spec R₂ =>
    (⟨⟨a⟩⟩ : St[schemeStack (Spec R₂)].obj V)) h₂)
  obtain ⟨F,hF,hL,hR⟩ := bigJFixed_loop_glued_overlap m γ y b J K x₁ x₂ y₁ y₂ r₁ r₂ e f (he r₁ r₂)
  let v₁ : St[schemeStack T] ⟶ St[schemeStack (Spec R₁)] := schemeStackMap f₁
  let v₂ : St[schemeStack T] ⟶ St[schemeStack (Spec R₂)] := schemeStackMap f₂
  let δ := (α_ v₁ t₁ p).symm ≪≫ β ≪≫ (α_ v₂ t₂ p)
  obtain ⟨G,hG,hg₁,hg₂⟩ := bigJFixed_overlap_family (t₁ ≫ p) (t₂ ≫ p) f₁ f₂ u δ (γ ≫ m.b) F hF
  refine ⟨G,hG,hL.trans ?_,hR.trans ?_⟩
  · dsimp only [l]
    erw [← coGrothendieck_map_comp_map t₁ p]
    exact hg₁
  · have hδ (Y : Scheme.{0}) (a : Y ⟶ T) :
        (δ.hom.as.app ⟨op Y⟩).toNatTrans.app ⟨⟨a⟩⟩ = cellAt β.hom ⟨op Y⟩ ⟨⟨a⟩⟩ := by
      change cellAt δ.hom ⟨op Y⟩ ⟨⟨a⟩⟩ = _
      simp only [δ,cellAt_trans_hom,Iso.symm_hom]
      erw [Category.id_comp,Category.comp_id]
    dsimp only [n]
    erw [← coGrothendieck_map_comp_map t₂ p]
    erw [hδ S u,hδ T (𝟙 T)] at hg₂
    exact hg₂
end HodgeAtoms.Stack
