module
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_cube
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
/-- On the refined marked test the node cell is compatible with the
prescribed comparison on the overlap of the two original charts. -/
theorem bigJFixed_origin_test
    (O₁ : BigJFixedOriginModel U₁) (O₂ : BigJFixedOriginModel U₂)
    (J : BigJFixedJointModel A U₁ U₂ g₁ g₂ η)
    (r₁ : m(J.θ₁) ≫ (y₀ U₁) ≅ m(J.o) ≫ m(J.y₁))
    (r₂ : m(J.θ₂) ≫ (y₀ U₂) ≅ m(J.o) ≫ m(J.y₂))
    (α : m(J.θ₁) ≫ (n₀ U₁) ≅ m(J.θ₂) ≫ (n₀ U₂))
    (hα : ∀ V x,
      fib[A.inc.left,V].map (cellAt α.hom V x) ≫ cellAt O₂.E.hom V (fib[schemeStackMap J.θ₂,V].obj x) ≫
        fib[A.chart.toCurve,V].map (cellAt r₂.hom V x) =
      (cellAt O₁.E.hom V (fib[schemeStackMap J.θ₁,V].obj x) ≫ fib[A.chart.toCurve,V].map (cellAt r₁.hom V x)) ≫
        cellAt J.γ.hom V (fib[schemeStackMap J.o,V].obj x))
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
    ∃ (ρ₁ : m(J.v) ≫ m(J.θ₁) ≅ m(J.E ≫ g₁) ≫ m(U₁.a))
      (ρ₂ : m(J.v) ≫ m(J.θ₂) ≅ m(J.E ≫ g₂) ≫ m(U₂.a)),
    ∀ V x,
      fib[(n₀ U₁),V].map (cellAt ρ₁.hom V x) ≫
        cellAt O₁.ν.hom V (fib[schemeStackMap (J.E ≫ g₁),V].obj x) ≫
        fib[z,V].map (cellAt β.hom V x) =
      cellAt α.hom V (fib[schemeStackMap J.v,V].obj x) ≫
        fib[(n₀ U₂),V].map (cellAt ρ₂.hom V x) ≫
        cellAt O₂.ν.hom V (fib[schemeStackMap (J.E ≫ g₂),V].obj x) := by
  have aux : ∀ {W Z D L : Scheme.{0}} (a : W ⟶ Z) (b : Z ⟶ L) (o : W ⟶ D) (k : D ⟶ L),
      a ≫ b = o ≫ k → Nonempty (m(a) ≫ m(b) ≅ m(o) ≫ m(k)) := by
    intro W Z D L a b o k h
    refine ⟨eqToIso ?_⟩
    change (schemeStackMap a).vcomp (schemeStackMap b) = (schemeStackMap o).vcomp (schemeStackMap k)
    rw [← schemeStackMap_comp_eq,← schemeStackMap_comp_eq,h]
  obtain ⟨ρ₁⟩ := aux _ _ _ _ J.hv₁
  obtain ⟨ρ₂⟩ := aux _ _ _ _ J.hv₂
  obtain ⟨d⟩ := aux _ _ _ _ J.hv
  refine ⟨ρ₁,ρ₂,?_⟩
  intro V x
  let w := fib[schemeStackMap J.v,V].obj x
  let t := fib[schemeStackMap J.j,V].obj x
  let u := fib[schemeStackMap J.e₀,V].obj t
  let : Quiver.IsThin (St[schemeStack A.chart.curve].obj V) :=
    fun _ _ => ⟨fun _ _ => Discrete.hom_eq (X := _) (Y := _)⟩
  let : fib[A.inc.left,V].Faithful := (isClosedImmersion_fibrewise_fullyFaithful A.inc.left
    ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp A.regular).1 V.as.unop).1
  obtain ⟨j₁,j₂,hj⟩ := hβ V x
  obtain ⟨w₁,w₂,hw⟩ := J.hη V t
  have hA := hα V w
  rw [O₁.hE,O₂.hE] at hA
  let x₁ := fib[schemeStackMap (J.E ≫ g₁),V].obj x
  let x₁' := fib[schemeStackMap g₁,V].obj u
  let d₁ := fib[schemeStackMap (s₀ U₁),V].map (cellAt ρ₁.hom V x) ≫ cellAt O₁.D.hom V x₁
  have h₁ := bigJFixed_origin_route fib[schemeStackMap H₁.a,V] fib[A.toNodes,V] fib[A.inc.left,V]
    fib[schemeStackMap A.inclusion,V] fib[A.chart.toCurve,V] fib[t₁,V] fib[z,V]
    (e.hom.as.app V).toNatTrans (H₁.ζ.hom.as.app V).toNatTrans d₁ j₁
    (cellAt H₁.ζ.inv V x₁') (congrArg (fun f => cellAt f V x₁') H₁.ζ.hom_inv_id)
    (cellAt p₁.hom V u) (cellAt r₁.hom V w)
    (fib[schemeStackMap J.y₁,V].map (cellAt d.hom V x)) w₁
  let x₂ := fib[schemeStackMap (J.E ≫ g₂),V].obj x
  let x₂' := fib[schemeStackMap g₂,V].obj u
  let d₂ := fib[schemeStackMap (s₀ U₂),V].map (cellAt ρ₂.hom V x) ≫ cellAt O₂.D.hom V x₂
  have h₂ := bigJFixed_origin_route fib[schemeStackMap H₂.a,V] fib[A.toNodes,V] fib[A.inc.left,V]
    fib[schemeStackMap A.inclusion,V] fib[A.chart.toCurve,V] fib[t₂,V] fib[z,V]
    (e.hom.as.app V).toNatTrans (H₂.ζ.hom.as.app V).toNatTrans d₂ j₂
    (cellAt H₂.ζ.inv V x₂') (congrArg (fun f => cellAt f V x₂') H₂.ζ.hom_inv_id)
    (cellAt p₂.hom V u) (cellAt r₂.hom V w)
    (fib[schemeStackMap J.y₂,V].map (cellAt d.hom V x)) w₂
  have hc := bigJFixed_origin_cube fib[A.inc.left,V] fib[z,V]
    (cellAt α.hom V w) (cellAt β.hom V x)
    (fib[A.toNodes,V].map d₁ ≫ cellAt H₁.ζ.hom V x₁)
    (fib[A.toNodes,V].map d₂ ≫ cellAt H₂.ζ.hom V x₂)
    (fib[t₁,V].map j₁) (fib[t₂,V].map j₂) (cellAt ξ.hom V u) hj _ _ _ (hη V u)
    _ _ _ hA _ _ _ ((J.γ.hom.as.app V).toNatTrans.naturality (cellAt d.hom V x)).symm
    _ _ hw h₁ h₂
  rw [O₁.hν,O₂.hν]
  unfold d₁ d₂ at hc
  erw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
    Category.assoc] at hc
  erw [Category.assoc]
  exact hc
end HodgeAtoms.Stack
