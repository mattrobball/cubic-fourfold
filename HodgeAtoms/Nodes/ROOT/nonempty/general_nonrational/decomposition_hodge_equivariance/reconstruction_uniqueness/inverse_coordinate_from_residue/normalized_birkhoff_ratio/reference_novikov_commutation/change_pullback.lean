module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The rational-to-complex coefficient change on total singular cohomology commutes with
pullback along any continuous map of topological spaces. -/
theorem ordinaryCohomologyPullback_change {X Y : TopCat.{0}} (f : X ⟶ Y)
    (a : OrdinaryCohomologyRing Y ℚ) :
    ordinaryCohomologyPullback ℂ f.hom
        (DirectSum.map (rationalToComplexCohomology Y) a) =
      DirectSum.map (rationalToComplexCohomology X)
        (ordinaryCohomologyPullback ℚ f.hom a) := by
  ext r
  show ((ordinaryCohomologyPullback ℂ f.hom).toLinearMap
        (DirectSum.map (rationalToComplexCohomology Y) a)) r =
      (DirectSum.map (rationalToComplexCohomology X)
        ((ordinaryCohomologyPullback ℚ f.hom).toLinearMap a)) r
  rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap]
  simp only [DirectSum.lmap_apply, DirectSum.map_apply]
  exact rationalToComplexCohomology_naturality f r (a r)

end HodgeAtoms
