module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.pointwise_etale_charts_cover_stack_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.etale_family_covering_stack_points_is_dm

/-! # Assembling pointwise étale charts into a Deligne–Mumford atlas -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An algebraic stack `X` with a smooth atlas `A` is Deligne–Mumford if every point of `A.U`
agrees in `|X|` with a point of some scheme `Z` mapping to `X` by a representable étale morphism. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.dm_of_pointwise_etale_charts"]
theorem dm_of_pointwise_etale_charts {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (A : SmoothAtlas X.toSchPseudofunctor)
    (hcov : ∀ u : A.U,
      ∃ (Z : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack Z) X) (z : Z),
        IsRepresentableWith (HoldsViaSome @Etale) q ∧
          StackPoints.ofScheme q z = StackPoints.ofScheme A.map u) :
    IsDeligneMumford X := by
  classical
  obtain ⟨Z, q, z, hq, hcover⟩ := pointwiseEtaleCharts_cover_stackPoints A hcov
  have hcoverFamily : ∀ p : StackPoints X, ∃ (u : A.U) (w : Z u),
      StackPoints.ofScheme (q u) w = p := by
    intro p
    obtain ⟨u, hu⟩ := hcover p
    exact ⟨u, z u, hu⟩
  exact etaleFamily_covering_stackPoints_isDeligneMumford hX Z q hq hcoverFamily

end HodgeAtoms.Stack
