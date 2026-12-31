module
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_joint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

variable {C M : StackOver Ground} {π : StackOver.Hom C M}
    {A : GWSmoothingAmbient π}
    {c : (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≫
        (show St[A.total.X] ⟶ St[A.base.X] from A.family.left) ≅
        sm(A.chart.family;A.chart.curve,A.chart.base) ≫
        (show St[schemeStack A.chart.base] ⟶ St[A.base.X] from A.chart.toBase)}
    {e : (show St[schemeStack A.locus] ⟶ St[A.nodes.X] from A.toNodes) ≫
      (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left) ≅
      sm(A.inclusion;A.locus,A.chart.curve) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
    {Q : StackInGroupoids.{0}} {z : St[Q] ⟶ St[A.nodes.X]} {R₁ R₂ : CommRingCat.{0}}
    {t₁ : St[schemeStack (Spec R₁)] ⟶ St[Q]} {t₂ : St[schemeStack (Spec R₂)] ⟶ St[Q]}
    {H₁ : BigJFixedMarkedChart A z t₁} {H₂ : BigJFixedMarkedChart A z t₂}
    {U₁ : BigJFixedChartModel A c e H₁} {U₂ : BigJFixedChartModel A c e H₂}
    {S : Scheme.{0}} {g₁ : S ⟶ Spec R₁} {g₂ : S ⟶ Spec R₂}
    {η : sm(g₁ ≫ H₁.a ≫ A.inclusion;S,A.chart.curve) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≅
      sm(g₂ ≫ H₂.a ≫ A.inclusion;S,A.chart.curve) ≫
      (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve)}
local notation "Z₀" U => pullback (BigJFixedChartModel.g U) A.inclusion
local notation "s₀" U => pullback.snd (BigJFixedChartModel.g U) A.inclusion
local notation "n₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ (id (α := St[schemeStack A.locus] ⟶ St[A.nodes.X]) A.toNodes)
local notation "y₀" U => sm(s₀ U;Z₀ U,A.locus) ≫ sm(A.inclusion;A.locus,A.chart.curve)
local notation "j₀" U => (BigJFixedChartModel.l U ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {BigJFixedChartModel.r U}))))
local notation "m(" f ")" => (id (α := St[schemeStack _] ⟶ St[schemeStack _]) (schemeStackMap f))

set_option cleanup.letToHave false in
/-- Each marked overlap admits a pointed joint model inducing the
specified descent cell and both of its fibre equations. -/
theorem bigJFixed_smoothing_refine
    (U₁ : BigJFixedChartModel A c e H₁) (U₂ : BigJFixedChartModel A c e H₂)
    (hc : IsTwoCartesianWithCell (F := A.total.X) (X := A.base.X)
      (F' := schemeStack A.chart.curve) (X' := schemeStack A.chart.base)
      A.family.left A.chart.toBase A.chart.toCurve (schemeStackMap A.chart.family) c)
    [Etale g₁] [Etale g₂] (ξ : m(g₁) ≫ t₁ ≅ m(g₂) ≫ t₂) (x : S) :
    ∃ (η : m(g₁ ≫ H₁.a ≫ A.inclusion) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve) ≅
        m(g₂ ≫ H₂.a ≫ A.inclusion) ≫ (show St[schemeStack A.chart.curve] ⟶ St[A.total.X] from A.chart.toCurve))
    (p₁ : m(g₁) ≫ (m(H₁.a) ≫ m(A.inclusion)) ≅ m(g₁ ≫ H₁.a ≫ A.inclusion))
    (p₂ : m(g₂) ≫ (m(H₂.a) ≫ m(A.inclusion)) ≅ m(g₂ ≫ H₂.a ≫ A.inclusion))
    (J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η)
    (β : m(J.E ≫ g₁) ≫ t₁ ≅ m(J.E ≫ g₂) ≫ t₂),
    x ∈ Set.range J.E ∧
    β ≪≫ (eqToIso (congrArg (fun f : St[schemeStack (Spec J.T)] ⟶ St[schemeStack (Spec R₂)] => f ≫ t₂)
      (schemeStackMap_comp_eq J.E g₂)) ≪≫ (α_ m(J.E) m(g₂) t₂)) =
    (eqToIso (congrArg (fun f : St[schemeStack (Spec J.T)] ⟶ St[schemeStack (Spec R₁)] => f ≫ t₁)
      (schemeStackMap_comp_eq J.E g₁)) ≪≫ (α_ m(J.E) m(g₁) t₁)) ≪≫ (m(J.E) ◁ᵢ ξ) ∧
    (∀ V u,
      fib[A.inc.left,V].map (fib[z,V].map (cellAt ξ.hom V u)) ≫
        fib[A.inc.left,V].map (cellAt H₂.ζ.inv V (fib[schemeStackMap g₂,V].obj u)) ≫
        cellAt e.hom V (fib[schemeStackMap H₂.a,V].obj (fib[schemeStackMap g₂,V].obj u)) ≫
        fib[A.chart.toCurve,V].map (cellAt p₂.hom V u) =
      (fib[A.inc.left,V].map (cellAt H₁.ζ.inv V (fib[schemeStackMap g₁,V].obj u)) ≫
        cellAt e.hom V (fib[schemeStackMap H₁.a,V].obj (fib[schemeStackMap g₁,V].obj u)) ≫
        fib[A.chart.toCurve,V].map (cellAt p₁.hom V u)) ≫ cellAt η.hom V u) ∧
    (∀ V x, ∃ (i : fib[schemeStackMap (J.E ≫ g₁),V].obj x ⟶
        fib[schemeStackMap g₁,V].obj (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x)))
        (j : fib[schemeStackMap (J.E ≫ g₂),V].obj x ⟶
        fib[schemeStackMap g₂,V].obj (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x))),
        cellAt β.hom V x ≫ fib[t₂,V].map j = fib[t₁,V].map i ≫
          cellAt ξ.hom V (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x))) := by
  have aux : ∀ {W X Y Z : Scheme.{0}} (a : W ⟶ X) (b : X ⟶ Y) (d : Y ⟶ Z),
      Nonempty (m(a) ≫ (m(b) ≫ m(d)) ≅ m(a ≫ b ≫ d)) := by
    intro W X Y Z a b d
    refine ⟨eqToIso ?_⟩
    change (schemeStackMap a).vcomp ((schemeStackMap b).vcomp (schemeStackMap d)) = _
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq]
    rfl
  obtain ⟨p₁⟩ := aux g₁ H₁.a A.inclusion
  obtain ⟨p₂⟩ := aux g₂ H₂.a A.inclusion
  obtain ⟨η,hη⟩ := bigJFixed_origin_overlap e H₁.ζ H₂.ζ p₁ p₂ ξ
  obtain ⟨J,hy⟩ := bigJFixed_marked_joint A U₁ U₂ g₁ g₂ η hc x
  let d : m(J.E) ≅ m(J.j) ≫ m(J.e₀) :=
    eqToIso ((congrArg schemeStackMap J.hj).trans (schemeStackMap_comp_eq _ _))
  obtain ⟨β,hb,hβ⟩ := bigJFixed_origin_refine
    (p₁ := m(J.E ≫ g₁)) (p₂ := m(J.E ≫ g₂)) (g₁ := m(g₁)) (g₂ := m(g₂))
    (schemeStackMap_comp_eq J.E g₁) (schemeStackMap_comp_eq J.E g₂) d ξ
  exact ⟨η,p₁,p₂,J,β,hy,hb,hη,hβ⟩
end HodgeAtoms.Stack
