module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation

/-! # Étale on some étale presentation, for a morphism of schemes

For a morphism of schemes `g : X ⟶ T` (all schemes of a universe `u`, no base), the morphism of
functors of points `h_g : h_X ⟶ h_T` is étale on some étale presentation of `h_X` if and only if
`g` is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- For a morphism of schemes `g : X ⟶ T`, the morphism `h_g : h_X ⟶ h_T` of functors of points
satisfies `HoldsViaSome @Etale` (for some étale presentation `a : h_U ⟶ h_X`, the scheme
morphism `U ⟶ T` represented by `a ≫ h_g` is étale) if and only if `g` is étale. -/
@[blueprint "def.stack_layer.users.obstruction_theory.child1_2"]
theorem holdsViaSome_etale_iff_scheme_etale_component {X T : Scheme.{u}} (g : X ⟶ T) :
    HoldsViaSome @Etale (yoneda.map g) ↔ Etale g := by
  constructor
  · rintro ⟨π, hπ⟩
    let e : π.U ⟶ X := yoneda.preimage π.a
    have heq : yoneda.map e = π.a := yoneda.map_preimage π.a
    have hes : Etale e ∧ Surjective e :=
      (etaleAtlas_yoneda_map_iff e).1 (heq ▸ π.isEtaleAtlas)
    have hpre : yoneda.preimage (π.a ≫ yoneda.map g) = e ≫ g :=
      yoneda.map_injective (by rw [Functor.map_preimage, Functor.map_comp, heq])
    rw [hpre] at hπ
    exact SmoothArtin.etale_surjective_precomposition_cancellation e g hes.1 hes.2 hπ
  · intro hg
    refine ⟨⟨X, yoneda.map (𝟙 X), (etaleAtlas_yoneda_map_iff (𝟙 X)).2 ⟨inferInstance,
      inferInstance⟩⟩, ?_⟩
    have hpre : yoneda.preimage (yoneda.map (𝟙 X) ≫ yoneda.map g) = g :=
      yoneda.map_injective (by rw [Functor.map_preimage, CategoryTheory.Functor.map_id, Category.id_comp])
    show Etale (yoneda.preimage (yoneda.map (𝟙 X) ≫ yoneda.map g))
    rw [hpre]
    exact hg

end HodgeAtoms.Stack
