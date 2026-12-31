module
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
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

set_option cleanup.letToHave false in
/-- The marked projection identity at the affine coordinate algebra of
the simultaneous refinement. -/
theorem bigJFixed_origin_affine
    (J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η)
    (ξ : m(g₁) ≫ t₁ ≅ m(g₂) ≫ t₂)
    (p₁ : m(g₁) ≫ (m(H₁.a) ≫ m(A.inclusion)) ≅ m(g₁ ≫ H₁.a ≫ A.inclusion))
    (p₂ : m(g₂) ≫ (m(H₂.a) ≫ m(A.inclusion)) ≅ m(g₂ ≫ H₂.a ≫ A.inclusion))
    (hη : ∀ V u,
      fib[A.inc.left,V].map (fib[z,V].map (cellAt ξ.hom V u)) ≫
        fib[A.inc.left,V].map (cellAt H₂.ζ.inv V (fib[schemeStackMap g₂,V].obj u)) ≫
        cellAt e.hom V (fib[schemeStackMap H₂.a,V].obj (fib[schemeStackMap g₂,V].obj u)) ≫
        fib[A.chart.toCurve,V].map (cellAt p₂.hom V u) =
      (fib[A.inc.left,V].map (cellAt H₁.ζ.inv V (fib[schemeStackMap g₁,V].obj u)) ≫
        cellAt e.hom V (fib[schemeStackMap H₁.a,V].obj (fib[schemeStackMap g₁,V].obj u)) ≫
        fib[A.chart.toCurve,V].map (cellAt p₁.hom V u)) ≫ cellAt η.hom V u)
    (β : m(J.E ≫ g₁) ≫ t₁ ≅ m(J.E ≫ g₂) ≫ t₂)
    (hβ : ∀ V x, ∃ (i : fib[schemeStackMap (J.E ≫ g₁),V].obj x ⟶
        fib[schemeStackMap g₁,V].obj (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x)))
        (j : fib[schemeStackMap (J.E ≫ g₂),V].obj x ⟶
        fib[schemeStackMap g₂,V].obj (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x))),
        cellAt β.hom V x ≫ fib[t₂,V].map j = fib[t₁,V].map i ≫
          cellAt ξ.hom V (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x))) :
    let _ := J.alg
    let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec J.V)⟩
    let x : St[schemeStack (Spec J.T)].obj V := ⟨⟨Spec.algebraMap J.T J.V⟩⟩
    let X₁ : St[schemeStack H₁.D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom J.m₁) ≫ H₁.k⟩⟩
    let X₂ : St[schemeStack H₂.D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom J.m₂) ≫ H₂.k⟩⟩
    let x₁ : St[schemeStack (Spec R₁)].obj V := ⟨⟨Spec.algebraMap J.T J.V ≫ J.E ≫ g₁⟩⟩
    let x₂ : St[schemeStack (Spec R₂)].obj V := ⟨⟨Spec.algebraMap J.T J.V ≫ J.E ≫ g₂⟩⟩
    ∃ b : fib[A.chart.toCurve,V].obj (fib[schemeStackMap H₁.d,V].obj X₁) ⟶
      fib[A.chart.toCurve,V].obj (fib[schemeStackMap H₂.d,V].obj X₂),
    ∀ (r₁ : fib[schemeStackMap H₁.s,V].obj X₁ ⟶ x₁) (r₂ : fib[schemeStackMap H₂.s,V].obj X₂ ⟶ x₂),
      cellAt H₁.χ.hom V X₁ ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap H₁.a,V].map r₁))) ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt H₁.ζ.hom V x₁) ≫
          fib[A.inc.left,V].map (fib[z,V].map (cellAt β.hom V x))) =
      fib[A.family.left,V].map b ≫ cellAt H₂.χ.hom V X₂ ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (fib[A.toNodes,V].map (fib[schemeStackMap H₂.a,V].map r₂))) ≫
        fib[A.family.left,V].map (fib[A.inc.left,V].map (cellAt H₂.ζ.hom V x₂)) := by
  intro alg V x X₁ X₂ x₁ x₂
  have aux : ∀ {X Y T : Scheme.{0}} (f : X ⟶ Y) (a : T ⟶ X),
      fib[schemeStackMap f,⟨op T⟩].obj ⟨⟨a⟩⟩ =
        (show St[schemeStack Y].obj ⟨op T⟩ from ⟨⟨a ≫ f⟩⟩) := by
    intro X Y T f a
    rw [schemeStackMap_def]
    rfl
  let y : St[schemeStack J.Z].obj V := ⟨⟨J.u⟩⟩
  have hy : fib[schemeStackMap J.r,V].obj y =
      fib[schemeStackMap J.r,V].obj (fib[schemeStackMap J.a₀,V].obj (fib[schemeStackMap J.j,V].obj x)) := by
    dsimp only [y,x,V]
    rw [aux,aux J.j,aux J.a₀,aux J.r,J.hu,Category.assoc,Category.assoc,
      ← Category.assoc J.v,J.hv,Category.assoc]
  have i₁ : fib[schemeStackMap J.y₁,V].obj y = fib[schemeStackMap H₁.d,V].obj X₁ := by
    dsimp only [y,X₁,V]
    rw [aux,aux,J.hd₁]
  have i₂ : fib[schemeStackMap J.y₂,V].obj y = fib[schemeStackMap H₂.d,V].obj X₂ := by
    dsimp only [y,X₂,V]
    rw [aux,aux,J.hd₂]
  have h := bigJFixed_origin_marked J ξ p₁ p₂ hη β hβ V x y hy X₁ X₂ (eqToHom i₁) (eqToHom i₂)
  dsimp only [x,V] at h
  exact h
end HodgeAtoms.Stack
