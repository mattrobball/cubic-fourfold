module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tildeChild2
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tildeChild4

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The chart map `M̃ → (awayι)^* O(n)` from the associated sheaf of the degree-`n` part of
`A_f` over `Spec A₍f₎`, adjoint to the map given by the canonical sections from
`projLocalFractions_basicOpen_sections`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tilde.child3"]
noncomputable def projTwistChartMap {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (n : ℤ) :
    tilde (ModuleCat.of (HomogeneousLocalization.Away 𝒜 f)
        (HodgeAtoms.degreeNLocalization 𝒜 hf hm n)) ⟶
      (Scheme.Modules.pullback (Proj.awayι 𝒜 f hf hm)).obj
        (Proj.twistingSheaf 𝒜 n) :=
  let Φ := Classical.choose (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n)
  (tilde.adjunction.homEquiv _
      ((Scheme.Modules.restrictFunctor (Proj.awayι 𝒜 f hf hm)).obj
        (Proj.twistingSheaf 𝒜 n))).symm (ModuleCat.ofHom
    (X := HodgeAtoms.degreeNLocalization 𝒜 hf hm n)
    (Y := moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor (Proj.awayι 𝒜 f hf hm)).obj
        (Proj.twistingSheaf 𝒜 n)))
    { toFun := fun c => (Proj.twistingSheaf 𝒜 n).presheaf.map
          (eqToHom ((Proj.awayι 𝒜 f hf hm).image_top_eq_opensRange.trans
            (Proj.opensRange_awayι 𝒜 f hf hm))).op (Φ f m hf hm c)
      map_add' := fun a b =>
        (congrArg _ (projTwistChartSection_add 𝒜 hf hm n a b)).trans (map_add _ _ _)
      map_smul' := fun r c => projTwistChartSection_smul 𝒜 hf hm n r c }) ≫
    (Scheme.Modules.restrictFunctorIsoPullback _).hom.app _

end HodgeAtoms
