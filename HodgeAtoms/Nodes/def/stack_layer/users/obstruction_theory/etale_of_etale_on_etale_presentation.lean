module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Let `g : T ⟶ S` be a morphism of schemes and `π` an étale presentation of the functor of
points `h_T`. If the morphism of presheaves `π.a ≫ yoneda.map g : h_{π.U} ⟶ h_S` is étale
(relative to Yoneda: all its base changes along morphisms from schemes are étale), then `g` is
étale. -/
@[blueprint "def.stack_layer.users.obstruction_theory.etale_of_etale_on_etale_presentation"]
theorem etale_of_etale_on_etale_presentation
    {T S : Scheme.{u}} (g : T ⟶ S)
    (π : EtalePresentation (yoneda.obj T))
    (hg : MorphismProperty.presheaf @Etale (π.a ≫ yoneda.map g)) :
    Etale g := by
  let e : π.U ⟶ T := yoneda.preimage π.a
  have heq : yoneda.map e = π.a := yoneda.map_preimage π.a
  have hes : Etale e ∧ Surjective e :=
    (etaleAtlas_yoneda_map_iff e).1 (heq ▸ π.isEtaleAtlas)
  have hcomp : Etale (e ≫ g) :=
    MorphismProperty.of_relative_map (F := yoneda) (by rw [Functor.map_comp, heq]; exact hg)
  exact SmoothArtin.etale_surjective_precomposition_cancellation e g hes.1 hes.2 hcomp

end HodgeAtoms.Stack
