module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Choosing the étale chart supplied at each point of a smooth atlas gives a family whose images
cover the point space of the stack. -/
@[blueprint "pointwise_etale_charts_cover_stack_points"]
theorem pointwiseEtaleCharts_cover_stackPoints {X : StackInGroupoids.{u}}
    (A : SmoothAtlas X.toSchPseudofunctor)
    (hcov : ∀ u : A.U,
      ∃ (Z : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack Z) X) (z : Z),
        IsRepresentableWith (HoldsViaSome @Etale) q ∧
          StackPoints.ofScheme q z = StackPoints.ofScheme A.map u) :
    ∃ (Z : A.U → Scheme.{u})
      (q : ∀ u, StackInGroupoids.Hom (schemeStack (Z u)) X) (z : ∀ u, Z u),
      (∀ u, IsRepresentableWith (HoldsViaSome @Etale) (q u)) ∧
        (∀ p : StackPoints X, ∃ u, StackPoints.ofScheme (q u) (z u) = p) := by
  classical
  refine ⟨fun u => (hcov u).choose, fun u => (hcov u).choose_spec.choose,
    fun u => (hcov u).choose_spec.choose_spec.choose,
    fun u => (hcov u).choose_spec.choose_spec.choose_spec.1, fun p => ?_⟩
  obtain ⟨u, rfl⟩ := smoothAtlas_pointOfScheme_surjective X A p
  exact ⟨u, (hcov u).choose_spec.choose_spec.choose_spec.2⟩

end HodgeAtoms.Stack
