module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Relative
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_local_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.cap_localization_radial

public section

open CategoryTheory AlgebraicTopology Topology Metric

namespace HodgeAtoms

/-- Two maps that send only the origin to `p`, and that near the origin are positive radial
rescalings of one map, induce the same map from the local homology at the origin. -/
@[blueprint "HodgeAtoms.capLocalization_germ"]
theorem capLocalization_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : TopCat.{0}} (p : M) (F₁ F₂ : TopCat.of E ⟶ M) (hF₁ : ∀ w : E, F₁ w = p ↔ w = 0)
    (hF₂ : ∀ w : E, F₂ w = p ↔ w = 0) (G : E → M) (δ : ℝ) (hδ : 0 < δ)
    (hG : ContinuousOn G (ball (0 : E) δ)) (hGp : ∀ w ∈ ball (0 : E) δ, G w = p ↔ w = 0)
    (c₁ c₂ : E → ℝ) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (h₀₁ : ∀ v, 0 < c₁ v)
    (h₀₂ : ∀ v, 0 < c₂ v) (h₁ : ∀ᶠ w in 𝓝 (0 : E), F₁ w = G (c₁ w • w))
    (h₂ : ∀ᶠ w in 𝓝 (0 : E), F₂ w = G (c₂ w • w))
    (hm₁ : Set.MapsTo F₁ ({0}ᶜ : Set E) ({p}ᶜ : Set M))
    (hm₂ : Set.MapsTo F₂ ({0}ᶜ : Set E) ({p}ᶜ : Set M)) (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap F₁ hm₁) (ModuleCat.of ℚ ℚ) n =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap F₂ hm₂) (ModuleCat.of ℚ ℚ) n := by
  have hsmall : ∀ (c : E → ℝ), Continuous c → ∀ᶠ w in 𝓝 (0 : E), c w • w ∈ ball (0 : E) δ := by
    intro c hc
    have hcont : ContinuousAt (fun w : E => c w • w) 0 := (hc.smul continuous_id).continuousAt
    refine hcont.preimage_mem_nhds ?_
    rw [smul_zero]
    exact ball_mem_nhds 0 hδ
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1
    (h₁.and (h₂.and ((hsmall c₁ hc₁).and (hsmall c₂ hc₂))))
  let l : E → ℝ := fun w => ρ / (1 + ‖w‖)
  have hden : ∀ w : E, 0 < 1 + ‖w‖ := fun w => by positivity
  have hl : Continuous l := continuous_const.div (by fun_prop) fun w => (hden w).ne'
  have hl0 : ∀ w, 0 < l w := fun w => div_pos hρ (hden w)
  have hlb : ∀ w : E, l w • w ∈ ball (0 : E) ρ := by
    intro w
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hl0 w).le, div_mul_eq_mul_div,
      div_lt_iff₀ (hden w)]
    nlinarith [norm_nonneg w]
  have hlm : Continuous fun w : E => l w • w := hl.smul continuous_id
  have hmaps : ∀ (F : TopCat.of E ⟶ M), (∀ w : E, F w = p ↔ w = 0) →
      Set.MapsTo (TopCat.ofHom ⟨fun w : E => F (l w • w), F.hom.continuous.comp hlm⟩)
        ({0}ᶜ : Set E) ({p}ᶜ : Set M) := by
    intro F hF w hw h0
    exact hw ((smul_eq_zero.1 ((hF _).1 h0)).resolve_left (hl0 w).ne')
  have hres : ∀ (F : TopCat.of E ⟶ M) (hF : ∀ w : E, F w = p ↔ w = 0)
      (hm : Set.MapsTo F ({0}ᶜ : Set E) ({p}ᶜ : Set M)),
      TopPair.singularHomologyMap (TopPair.ofSubsetMap F hm) (ModuleCat.of ℚ ℚ) n =
        TopPair.singularHomologyMap (TopPair.ofSubsetMap _ (hmaps F hF)) (ModuleCat.of ℚ ℚ) n :=
    fun F hF hm => capLocalization_rescale p F hF l hl hl0 _ (fun _ => rfl) hm (hmaps F hF) n
  rw [hres F₁ hF₁ hm₁, hres F₂ hF₂ hm₂]
  have hrad : ∀ (c : E → ℝ) (w : E), (c (l w • w) * l w) • w = c (l w • w) • l w • w :=
    fun c w => mul_smul _ _ _
  refine capLocalization_radial p G (ball (0 : E) δ) (convex_ball 0 δ) hG hGp
    (fun w => c₁ (l w • w) * l w) (fun w => c₂ (l w • w) * l w)
    ((hc₁.comp hlm).mul hl) ((hc₂.comp hlm).mul hl) (fun w => mul_pos (h₀₁ _) (hl0 w))
    (fun w => mul_pos (h₀₂ _) (hl0 w)) (fun w => ?_) (fun w => ?_) _ _ (fun w => ?_)
    (fun w => ?_) _ _ n
  · rw [hrad]
    exact (h _ (hlb w)).2.2.1
  · rw [hrad]
    exact (h _ (hlb w)).2.2.2
  · rw [hrad]
    exact (h _ (hlb w)).1
  · rw [hrad]
    exact (h _ (hlb w)).2.1

end HodgeAtoms
