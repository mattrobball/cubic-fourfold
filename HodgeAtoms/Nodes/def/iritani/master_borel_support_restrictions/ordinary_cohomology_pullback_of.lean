module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

namespace HodgeAtoms

/-- Cohomology pullback of ordinary cohomology rings along a continuous map acts on a single
degree summand. This is the companion of `ordinaryCohomologyPullback_toLinearMap`, restated here so
files in the `master_borel_support_restrictions` development do not need to import the deep ROOT
development it was originally proved in. -/
theorem masterBorelSupportGysin_ordinaryCohomologyPullback_of {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (q : ℕ)
    (a : (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    ordinaryCohomologyPullback ℂ f (DirectSum.of _ q a) =
      DirectSum.of _ q ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) q).hom a) := by
  have h := ordinaryCohomologyPullback_toLinearMap (K := ℂ) (X := TopCat.of A) (Z := TopCat.of B)
    (f := TopCat.ofHom f)
  refine (LinearMap.congr_fun h (DirectSum.of _ q a)).trans ?_
  exact DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f) n).hom) q a

/-- The unit of the ordinary complex cohomology ring of a topological space is the degree-zero
unit class placed in degree `0`. Restated here for the same reason as
`masterBorelSupportGysin_ordinaryCohomologyPullback_of`. -/
theorem masterBorelSupportGysin_one_ordinaryCohomologyRing (Z : Type) [TopologicalSpace Z] :
    (1 : OrdinaryCohomologyRing Z ℂ) =
      DirectSum.of (fun n : ℕ =>
        ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0
        (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z)) := by
  rw [TopCat.singularCohomologyZeroOne_def]
  exact (singularCohomologyCupAlgebra (TopCat.of Z) ℂ).2.1

end HodgeAtoms
