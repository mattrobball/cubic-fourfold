module
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_change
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
/-- On the common pointed curve the ambient comparison agrees with the
refined overlap cell under the normalized Cartesian projections. -/
theorem bigJFixed_origin_marked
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
          cellAt ξ.hom V (fib[schemeStackMap J.e₀,V].obj (fib[schemeStackMap J.j,V].obj x)))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : St[schemeStack (Spec J.T)].obj V)
    (y : St[schemeStack J.Z].obj V)
    (hy : fib[schemeStackMap J.r,V].obj y =
      fib[schemeStackMap J.r,V].obj (fib[schemeStackMap J.a₀,V].obj (fib[schemeStackMap J.j,V].obj x)))
    (X₁ : St[schemeStack H₁.D].obj V) (X₂ : St[schemeStack H₂.D].obj V)
    (i₁ : fib[schemeStackMap J.y₁,V].obj y ⟶ fib[schemeStackMap H₁.d,V].obj X₁)
    (i₂ : fib[schemeStackMap J.y₂,V].obj y ⟶ fib[schemeStackMap H₂.d,V].obj X₂) :
    let x₁ := fib[schemeStackMap (J.E ≫ g₁),V].obj x
    let x₂ := fib[schemeStackMap (J.E ≫ g₂),V].obj x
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
  intro x₁ x₂
  let t := fib[schemeStackMap J.j,V].obj x
  let u := fib[schemeStackMap J.e₀,V].obj t
  let y' := fib[schemeStackMap J.a₀,V].obj t
  let : Quiver.IsThin (St[schemeStack A.chart.base].obj V) :=
    fun _ _ => ⟨fun _ _ => Discrete.hom_eq (X := _) (Y := _)⟩
  let gB : Groupoid (St[schemeStack A.chart.base].obj V) := @Groupoid.ofIsGroupoid _ _ ((schemeStack A.chart.base).isGroupoid V.as.unop)
  let gY : Groupoid (St[schemeStack A.chart.curve].obj V) := @Groupoid.ofIsGroupoid _ _ ((schemeStack A.chart.curve).isGroupoid V.as.unop)
  let gC : Groupoid (St[A.total.X].obj V) := @Groupoid.ofIsGroupoid _ _ ((A.total.X).isGroupoid V.as.unop)
  let gM : Groupoid (St[A.base.X].obj V) := @Groupoid.ofIsGroupoid _ _ ((A.base.X).isGroupoid V.as.unop)
  let v := fib[A.chart.toCurve,V]
  let π' := fib[A.family.left,V]
  let n := fib[A.inc.left,V]
  let a := fib[A.toNodes,V]
  let G := fib[z,V] ⋙ n
  obtain ⟨j₁,j₂,hj⟩ := hβ V x
  obtain ⟨b₁,b₂,hb⟩ := J.hη V t
  have hh := J.hγ V y
  rw [hy] at hh
  obtain ⟨l₁,l₂,hl⟩ := hh
  obtain ⟨l₁',l₂',hl'⟩ := J.hγ V y'
  refine ⟨inv (v.map i₁) ≫ cellAt J.γ.hom V y ≫ v.map i₂,?_⟩
  intro r₁ r₂
  let z₁ := fib[schemeStackMap g₁,V].obj u
  let w₁ := fib[schemeStackMap H₁.a,V] ⋙ a ⋙ n
  let X₁' := fib[schemeStackMap H₁.δ,V].obj z₁
  have hi₁ : IsIso (cellAt U₁.E.hom V z₁) := ((schemeStack A.chart.curve).isGroupoid V.as.unop).all_isIso _
  let i₁' := b₁ ≫ inv (cellAt p₁.hom V u) ≫ @inv _ _ _ _ _ hi₁
  have hn₁ := H₁.norm V z₁
  rw [U₁.hχ] at hn₁
  obtain ⟨K₁,hK₁,h₁⟩ := bigJFixed_origin_normalized v π' fib[schemeStackMap A.chart.family,V]
    fib[A.chart.toBase,V] (c.hom.as.app V).toNatTrans
    fib[schemeStackMap ((H₁.a ≫ A.inclusion) ≫ A.chart.family),V] w₁ (U₁.β.hom.as.app V).toNatTrans
    i₁ i₁' l₁ l₁' (cellAt U₁.F.hom V X₁) (cellAt U₁.F.hom V X₁')
    (cellAt H₁.q.hom V z₁) (cellAt H₁.η.hom V z₁) hn₁
  have hu₁ : n.map (cellAt H₁.ζ.inv V z₁) ≫ n.map (cellAt H₁.ζ.hom V z₁) = 𝟙 _ := by
    erw [← n.map_comp,show cellAt H₁.ζ.inv V z₁ ≫ cellAt H₁.ζ.hom V z₁ = 𝟙 _ from
      congrArg (fun f => cellAt f V z₁) H₁.ζ.inv_hom_id,n.map_id]
  have hζ₁ : w₁.map j₁ ≫ n.map (cellAt H₁.ζ.hom V z₁) =
      n.map (cellAt H₁.ζ.hom V x₁) ≫ (fib[t₁,V] ⋙ G).map j₁ := by
    have h := congrArg n.map ((H₁.ζ.hom.as.app V).toNatTrans.naturality j₁)
    erw [n.map_comp,n.map_comp] at h
    exact h
  let z₂ := fib[schemeStackMap g₂,V].obj u
  let w₂ := fib[schemeStackMap H₂.a,V] ⋙ a ⋙ n
  let X₂' := fib[schemeStackMap H₂.δ,V].obj z₂
  have hi₂ : IsIso (cellAt U₂.E.hom V z₂) := ((schemeStack A.chart.curve).isGroupoid V.as.unop).all_isIso _
  let i₂' := b₂ ≫ inv (cellAt p₂.hom V u) ≫ @inv _ _ _ _ _ hi₂
  have hn₂ := H₂.norm V z₂
  rw [U₂.hχ] at hn₂
  obtain ⟨K₂,hK₂,h₂⟩ := bigJFixed_origin_normalized v π' fib[schemeStackMap A.chart.family,V]
    fib[A.chart.toBase,V] (c.hom.as.app V).toNatTrans
    fib[schemeStackMap ((H₂.a ≫ A.inclusion) ≫ A.chart.family),V] w₂ (U₂.β.hom.as.app V).toNatTrans
    i₂ i₂' l₂ l₂' (cellAt U₂.F.hom V X₂) (cellAt U₂.F.hom V X₂')
    (cellAt H₂.q.hom V z₂) (cellAt H₂.η.hom V z₂) hn₂
  have hu₂ : n.map (cellAt H₂.ζ.inv V z₂) ≫ n.map (cellAt H₂.ζ.hom V z₂) = 𝟙 _ := by
    erw [← n.map_comp,show cellAt H₂.ζ.inv V z₂ ≫ cellAt H₂.ζ.hom V z₂ = 𝟙 _ from
      congrArg (fun f => cellAt f V z₂) H₂.ζ.inv_hom_id,n.map_id]
  have hζ₂ : w₂.map j₂ ≫ n.map (cellAt H₂.ζ.hom V z₂) =
      n.map (cellAt H₂.ζ.hom V x₂) ≫ (fib[t₂,V] ⋙ G).map j₂ := by
    have h := congrArg n.map ((H₂.ζ.hom.as.app V).toNatTrans.naturality j₂)
    erw [n.map_comp,n.map_comp] at h
    exact h
  have he : ∀ x, inv (cellAt e.inv V x) = cellAt e.hom V x := fun x =>
    (cancel_epi (cellAt e.inv V x)).mp ((IsIso.hom_inv_id _).trans
      (congrArg (fun f => cellAt f V x) e.inv_hom_id).symm)
  have hη' := hη V u
  rw [← he,← he] at hη'
  have hs := @bigJFixed_origin_section _ _ gY gC v _ _ _ _ _ _ _ _ _ _ _ _ (cellAt U₁.E.hom V z₁) (cellAt U₂.E.hom V z₂)
    (cellAt p₁.hom V u) (cellAt p₂.hom V u) b₁ b₂
    (cellAt e.inv V (fib[schemeStackMap H₁.a,V].obj z₁))
    (cellAt e.inv V (fib[schemeStackMap H₂.a,V].obj z₂))
    _ _ _ _ hu₁ hu₂ (G.map (cellAt ξ.hom V u)) (cellAt η.hom V u) (cellAt J.γ.hom V y') hη' hb
  have hδ := congrArg G.map hj
  erw [G.map_comp,G.map_comp] at hδ
  refine @bigJFixed_origin_change _ _ _ _ _ _ gC gM π' w₁ (fib[t₁,V] ⋙ G) w₂ (fib[t₂,V] ⋙ G) _ _ _ _ _ _ r₁ r₂ j₁ j₂
    _ _ _ _ hζ₁ hζ₂ _ _ hδ _ _ _ _ _ ?_
  rw [U₁.hχ,U₂.hχ]
  refine @bigJFixed_origin_line _ _ gC gM π' _ _ _ _ _ _ _ _ _ _ _ _ (v.map i₁) (v.map i₂) (cellAt J.γ.hom V y)
    (cellAt J.γ.hom V y')
    (cellAt c.hom V _ ≫ fib[A.chart.toBase,V].map l₁)
    (cellAt c.hom V _ ≫ fib[A.chart.toBase,V].map l₂)
    (cellAt c.hom V _ ≫ fib[A.chart.toBase,V].map l₁')
    (cellAt c.hom V _ ≫ fib[A.chart.toBase,V].map l₂')
    (cellAt J.β.hom V (fib[schemeStackMap J.r,V].obj y')) ?_ ?_ K₁ K₂ _ _ hK₁ hK₂
    _ _ _ ?_ _ _ (h₁ (r₁ ≫ j₁)) (h₂ (r₂ ≫ j₂))
  · erw [Category.assoc]; exact hl
  · erw [Category.assoc]; exact hl'
  · rw [U₁.hη,U₂.hη]
    exact hs
end HodgeAtoms.Stack
