module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections

@[expose] public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The canonical basic-open section family supplied by
`projLocalFractions_basicOpen_sections` is additive on each degree-localized module. -/
@[blueprint "def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tilde.child4"]
theorem projTwistChartSection_add {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (n : ℤ) :
    let Φ := Classical.choose (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n)
    ∀ (a b : HodgeAtoms.degreeNLocalization 𝒜 hf hm n),
      Φ f m hf hm (a + b) = Φ f m hf hm a + Φ f m hf hm b := by
  dsimp only
  intro a b
  have hpt := (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n).choose_spec.1
  apply Subtype.ext
  funext x
  rw [hpt f m hf hm (a + b) x, AlgebraicGeometry.Proj.twistingSheaf.add_apply _ _ x,
    hpt f m hf hm a x, hpt f m hf hm b x, Submodule.coe_add, map_add]

end HodgeAtoms
