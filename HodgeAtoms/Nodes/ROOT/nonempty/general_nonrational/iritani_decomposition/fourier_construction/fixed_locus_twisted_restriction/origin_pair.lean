module
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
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

/-- On the common origin the simultaneous curve comparison determines
a comparison of the node maps from both marked models. -/
theorem bigJFixed_origin_pair
    (O₁ : BigJFixedOriginModel U₁) (O₂ : BigJFixedOriginModel U₂)
    (J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η) :
    ∃     (r₁ : m(J.θ₁) ≫ (y₀ U₁) ≅ m(J.o) ≫ m(J.y₁))
    (r₂ : m(J.θ₂) ≫ (y₀ U₂) ≅ m(J.o) ≫ m(J.y₂))
    (α : m(J.θ₁) ≫ (n₀ U₁) ≅ m(J.θ₂) ≫ (n₀ U₂)),
    ∀ V x,
      fib[A.inc.left,V].map (cellAt α.hom V x) ≫ cellAt O₂.E.hom V (fib[schemeStackMap J.θ₂,V].obj x) ≫
        fib[A.chart.toCurve,V].map (cellAt r₂.hom V x) =
      (cellAt O₁.E.hom V (fib[schemeStackMap J.θ₁,V].obj x) ≫ fib[A.chart.toCurve,V].map (cellAt r₁.hom V x)) ≫
        cellAt J.γ.hom V (fib[schemeStackMap J.o,V].obj x) := by
  have aux : ∀ {W Z L Y D : Scheme.{0}} (a : W ⟶ Z) (b : Z ⟶ L) (f : L ⟶ Y) (o : W ⟶ D)
      (k : D ⟶ Y), o ≫ k = (a ≫ b) ≫ f → Nonempty (m(a) ≫ (m(b) ≫ m(f)) ≅ m(o) ≫ m(k)) := by
    intro W Z L Y D a b f o k h
    refine ⟨eqToIso ?_⟩
    change (schemeStackMap a).vcomp ((schemeStackMap b).vcomp (schemeStackMap f)) =
      (schemeStackMap o).vcomp (schemeStackMap k)
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,h,Category.assoc]
  obtain ⟨r₁⟩ := aux _ _ _ _ _ J.hy₁
  obtain ⟨r₂⟩ := aux _ _ _ _ _ J.hy₂
  exact ⟨r₁,r₂,bigJFixed_origin_lift ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp A.regular).1 O₁.E O₂.E r₁ r₂ J.γ⟩
end HodgeAtoms.Stack
