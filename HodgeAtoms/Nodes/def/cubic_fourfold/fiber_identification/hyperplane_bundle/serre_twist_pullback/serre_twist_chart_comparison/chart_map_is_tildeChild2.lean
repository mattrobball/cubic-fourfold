module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Restricting the canonical basic-open section family from
`projLocalFractions_basicOpen_sections` along `Proj.awayι` preserves its scalar law. -/
@[blueprint "def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback.serre_twist_chart_comparison.chart_map_is_tilde.child2"]
theorem projTwistChartSection_smul {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} {m : ℕ}
    (hf : f ∈ 𝒜 m) (hm : 0 < m) (n : ℤ) :
    let Φ := Classical.choose (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n)
    ∀ (r : HomogeneousLocalization.Away 𝒜 f)
      (c : HodgeAtoms.degreeNLocalization 𝒜 hf hm n),
    (Proj.twistingSheaf 𝒜 n).presheaf.map
        (eqToHom ((Proj.awayι 𝒜 f hf hm).image_top_eq_opensRange.trans
          (Proj.opensRange_awayι 𝒜 f hf hm))).op (Φ f m hf hm (r • c)) =
      r • (show moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor
          (Proj.awayι 𝒜 f hf hm)).obj (Proj.twistingSheaf 𝒜 n)) from
        (Proj.twistingSheaf 𝒜 n).presheaf.map
          (eqToHom ((Proj.awayι 𝒜 f hf hm).image_top_eq_opensRange.trans
            (Proj.opensRange_awayι 𝒜 f hf hm))).op (Φ f m hf hm c)) := by
  intro Φ r c
  have hΦ : Φ f m hf hm (r • c) =
      (Proj.awayToSection 𝒜 f).hom r • Φ f m hf hm c :=
    (HodgeAtoms.projLocalFractions_basicOpen_sections 𝒜 n).choose_spec.2.2.1
      f m hf hm r c
  have heq : (Proj.awayι 𝒜 f hf hm) ''ᵁ ⊤ = Proj.basicOpen 𝒜 f :=
    (Proj.awayι 𝒜 f hf hm).image_top_eq_opensRange.trans
      (Proj.opensRange_awayι 𝒜 f hf hm)
  have hres : (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom heq).op
        (Φ f m hf hm (r • c)) =
      (Proj 𝒜).presheaf.map (eqToHom heq).op ((Proj.awayToSection 𝒜 f).hom r) •
        (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom heq).op (Φ f m hf hm c) := by
    rw [hΦ]
    exact Scheme.Modules.map_smul _ _ _ _
  have happLE : (Proj.awayι 𝒜 f hf hm).appLE (Proj.basicOpen 𝒜 f) ⊤
        (Proj.top_le_awayι_preimage_basicOpen hf hm) =
      (Proj 𝒜).presheaf.map (eqToHom heq).op ≫
        ((Proj.awayι 𝒜 f hf hm).appIso ⊤).hom := by
    simp [Scheme.Hom.appIso_hom']
  have hring : ((Proj.awayι 𝒜 f hf hm).appIso ⊤).hom
        ((Proj 𝒜).presheaf.map (eqToHom heq).op ((Proj.awayToSection 𝒜 f).hom r)) =
      (Scheme.ΓSpecIso _).inv r := by
    have h := ConcreteCategory.congr_hom
      (AlgebraicGeometry.Proj.awayToSection_comp_awayι_appLE hf hm) r
    simp only [happLE, CategoryTheory.ConcreteCategory.comp_apply] at h
    exact h
  have hscalar : (Proj 𝒜).presheaf.map (eqToHom heq).op ((Proj.awayToSection 𝒜 f).hom r) =
      ((Proj.awayι 𝒜 f hf hm).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv r) := by
    rw [← hring]
    exact (Iso.inv_hom_id_apply _ _).symm
  have hsmul : (((Proj.awayι 𝒜 f hf hm).appIso ⊤).inv ((Scheme.ΓSpecIso _).inv r)) •
        ((Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom heq).op (Φ f m hf hm c)) =
      r • (show moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor
            (Proj.awayι 𝒜 f hf hm)).obj (Proj.twistingSheaf 𝒜 n)) from
          (Proj.twistingSheaf 𝒜 n).presheaf.map (eqToHom heq).op (Φ f m hf hm c)) := rfl
  exact hres.trans (by rw [hscalar]; exact hsmul)

end HodgeAtoms
