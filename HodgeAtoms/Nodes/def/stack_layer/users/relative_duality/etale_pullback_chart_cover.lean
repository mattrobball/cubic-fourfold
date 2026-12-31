module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_core
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_core
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_pullback_chart_cover_transport

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pullback charts along an induced étale geometric morphism cover: for a covering family
of the small étale site of `X`, there are charts of the small étale site of `X'` indexed by
the same type, each carrying a section of the inverse image of the sheafified representable
of the corresponding chart of `X`, and the family covers the terminal object. -/
@[blueprint "induced_etale_chart_cover_index"]
theorem inducedEtaleChartCoverOfCoversTop {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {I : Type (u + 1)} (cov : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hcov : (etaleTopology X.toSchPseudofunctor).CoversTop cov) :
    ∃ (W : I → AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (p : ∀ i, ((inducedEtaleGeometricMorphism g hX hX').L.obj
          ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj (cov i)))).obj.obj (op (W i))),
      (etaleTopology X'.toSchPseudofunctor).CoversTop W := by
  classical
  -- Chart-level core: pullback charts along `g` cover and carry section pairs.
  obtain ⟨W, hcovW, hsect⟩ := etaleChartCoverCore g hX hX' cov hcov
  -- Transport each section pair to a section of the inverse image sheaf.
  exact ⟨W, fun i => Classical.choice (inducedEtaleChartCoverTransport g hX hX' (cov i) (W i)
    (Classical.choice (hsect i))), hcovW⟩

end HodgeAtoms.Stack
