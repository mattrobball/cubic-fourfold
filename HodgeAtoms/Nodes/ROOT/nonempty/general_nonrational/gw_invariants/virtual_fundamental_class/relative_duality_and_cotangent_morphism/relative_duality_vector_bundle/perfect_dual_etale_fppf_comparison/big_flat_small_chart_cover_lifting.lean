module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.PrecoverageCriterion
import TauCeti.CategoryTheory.Sites.DenseSubsite.InducedTopology
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_pullback_covering
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- The forgetful functor from scheme charts to the small étale site lifts étale covers to the
auxiliary topology of scheme objects: the inverse image of an étale covering sieve is covering
for `schemeObjectSite`. Step of `big_flat_small_etale_geometric_morphism`. -/
@[blueprint "big_flat_small_chart_cover_lifting"]
theorem bigFlatSmallChartCoverLifting
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}) :
    (inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)).IsCocontinuous
      (schemeObjectSite (sliceExtension F)) (etaleTopology (sliceExtension F)) := by
  have : (etalePrecoverage (sliceExtension F)).HasPullbacks :=
    etalePrecoverage_hasPullbacks _
  have : (etalePrecoverage (sliceExtension F)).IsStableUnderBaseChange :=
    etalePrecoverage_stableBaseChange _
  have pullbackGen : ∀ {Xc : InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
        (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)}
      {R : Presieve ((inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)).obj Xc)},
      R ∈ (etalePrecoverage (sliceExtension F)).toCoverage
          ((inducedFunctor
            (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)).obj Xc) →
      (Sieve.generate R).functorPullback (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)) ∈
        (((etalePrecoverage (sliceExtension F)).toCoverage.toPrecoverage.comap (inducedFunctor
          (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object))).toGrothendieck
            Xc) := by
    intro Xc R hR
    have hR' : R ∈ etalePrecoverage (sliceExtension F)
        ((inducedFunctor
          (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)).obj Xc) := by
      simpa using hR
    obtain ⟨Q, hQmap, hQle⟩ := schemeChart_pullbackCovering (sliceExtension F) hR'
    have hQ : Q ∈ (etalePrecoverage (sliceExtension F)).comap (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)) Xc :=
      Precoverage.mem_comap_iff.mpr hQmap
    have hmem := (Precoverage.functorPullback_mem_and_functorPushforward_mem_of_refinement
      (etalePrecoverage (sliceExtension F)) (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object)) hQ hQle).1
    simpa using hmem
  change (inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)).IsCocontinuous
    ((Precoverage.comap (inducedFunctor
      (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object))
      (etalePrecoverage (sliceExtension F))).toGrothendieck)
    ((etalePrecoverage (sliceExtension F)).toGrothendieck)
  refine Stacks.CategoryTheory.Functor.isCocontinuous_toGrothendieck_of_forall_pullback _ _ _ ?_
  intro T X g R hR
  have hgen : Sieve.generate R ∈
      ((etalePrecoverage (sliceExtension F)).toCoverage).toGrothendieck X := by
    rw [Precoverage.toGrothendieck_toCoverage]
    exact Precoverage.generate_mem_toGrothendieck hR
  have hmem := ((etalePrecoverage (sliceExtension F)).toCoverage).functorPullback_mem_toGrothendieck_comap_of_functorPullback_mem
    (inducedFunctor (fun Q : SchemeChartEtaleObjectData (sliceExtension F) => Q.object))
    pullbackGen hgen T g
  simpa using hmem

end HodgeAtoms.Stack
