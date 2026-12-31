module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.flasque_edge

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CochainComplex.HomComplex

namespace HodgeAtoms

-- Register the existing additivity instance for this file: `attribute [local instance]`
-- does not reach instance search during `mapHomologicalComplex` elaboration here.
local instance {T : Type} [TopologicalSpace T] :
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor (TopCat.of T)).Additive :=
  globalSectionsFunctor_additive_ofTop

variable (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]

/-- Naturality of the flasque hypercohomology-to-global-sections equivalence in the
complex. Every hypercohomology class of a bounded-below termwise flasque complex is a
Hom-complex cocycle class (through the equivalence itself), and on cocycle classes both
sides are computed by cocycle evaluation. -/
theorem hypercohomologyAddEquivGlobalSections_naturality
    (B B' : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (NB NB' : ℤ)
    [B.IsStrictlyGE NB] [B'.IsStrictlyGE NB']
    (hB : ∀ q, (B.X q).IsFlasque) (hB' : ∀ q, (B'.X q).IsFlasque)
    (f : B ⟶ B') (n : ℤ) (x : Hypercohomology X B n) :
    hypercohomologyAddEquivGlobalSections X B' NB' hB' n
        (hypercohomologyMap X f n x) =
      HomologicalComplex.homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
          (TopCat.of (ComplexPoint X))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map f) n
        (hypercohomologyAddEquivGlobalSections X B NB hB n x) := by
  let A₀ := TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))
  let eB := hypercohomologyAddEquivGlobalSections X B NB hB n
  let evB := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections
    (TopCat.of (ComplexPoint X)) B
  let hEvB := (HomologicalComplex.homologyMapIso evB n).addCommGroupIsoToAddEquiv
  let c := (homologyAddEquiv A₀ B n) (hEvB.symm (eB x))
  obtain ⟨z, hz⟩ := c.mk_surjective
  have hx : x = Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
      ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
        Cocycle.equivHomShift.symm z) := by
    apply eB.injective
    rw [hypercohomologyAddEquivGlobalSections_cocycleClass]
    change eB x = hEvB ((homologyAddEquiv A₀ B n).symm (CohomologyClass.mk z))
    simp only [hz, c, AddEquiv.symm_apply_apply, AddEquiv.apply_symm_apply]
  rw [hx, cocycleClass_hypercohomologyMap,
    hypercohomologyAddEquivGlobalSections_cocycleClass,
    hypercohomologyAddEquivGlobalSections_cocycleClass]
  exact cocycleEval_postcomp X B B' f n z

end HodgeAtoms
