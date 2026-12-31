module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.chart_coordinate.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In the affine chart where the coordinate `s` is one, a point lies in the basic open set of
another linear coordinate `m` if and only if the value of `m` there is not zero. -/
theorem symmetricAlgebraChart_mem_basicOpen_iff {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (s m : M)
    (y : Spec (CommRingCat.of (SymmetricAlgebra R M ⧸
      Ideal.span {SymmetricAlgebra.ι R M s - 1}))) :
    ((symmetricAlgebraChartIsoSpec (R := R) s).inv ≫
      (Proj.basicOpen (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M s)).ι) y ∈
        Proj.basicOpen (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M m) ↔
      Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M s - 1}) (SymmetricAlgebra.ι R M m) ∉
        y.asIdeal := by
  have hφ := symmetricAlgebraChartIsoSpec_inv_comp_ι (R := R) s
  rw [hφ, Scheme.Hom.comp_apply]
  have hpre : Proj.awayι (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M s)
        (SymmetricAlgebra.ι_mem_grading_one s) zero_lt_one
        (Spec.map (CommRingCat.ofHom
          (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom) y) ∈
        Proj.basicOpen (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M m) ↔
      Spec.map (CommRingCat.ofHom
          (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom) y ∈
        (TopologicalSpace.Opens.map (Proj.awayι (SymmetricAlgebra.grading R M)
          (SymmetricAlgebra.ι R M s) (SymmetricAlgebra.ι_mem_grading_one s)
            zero_lt_one).base).obj
          (Proj.basicOpen (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M m)) :=
    Iff.rfl
  rw [hpre,
    Proj.awayι_preimage_basicOpen (SymmetricAlgebra.grading R M)
      (SymmetricAlgebra.ι_mem_grading_one s) zero_lt_one
      (SymmetricAlgebra.ι_mem_grading_one m) one_pos]
  have hbasic : (Spec.map (CommRingCat.ofHom
        (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom) y) ∈
        PrimeSpectrum.basicOpen
          (HomogeneousLocalization.Away.isLocalizationElem
            (SymmetricAlgebra.ι_mem_grading_one s) (SymmetricAlgebra.ι_mem_grading_one m)) ↔
      HomogeneousLocalization.Away.isLocalizationElem
          (SymmetricAlgebra.ι_mem_grading_one s) (SymmetricAlgebra.ι_mem_grading_one m) ∉
        (Spec.map (CommRingCat.ofHom
          (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom) y).asIdeal :=
    PrimeSpectrum.mem_basicOpen _ _
  refine hbasic.trans ?_
  have hz : (Spec.map (CommRingCat.ofHom
        (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom) y).asIdeal =
      Ideal.comap (CommRingCat.ofHom
        (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom
        y.asIdeal := by
    show (PrimeSpectrum.comap (CommRingCat.ofHom
      (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom y).asIdeal =
        Ideal.comap (CommRingCat.ofHom
          (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom y.asIdeal
    exact PrimeSpectrum.comap_asIdeal _ _
  rw [hz]
  rw [show (¬ (HomogeneousLocalization.Away.isLocalizationElem
          (SymmetricAlgebra.ι_mem_grading_one s) (SymmetricAlgebra.ι_mem_grading_one m) ∈
          Ideal.comap (CommRingCat.ofHom
            (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom
            y.asIdeal)) ↔
        ¬ ((CommRingCat.ofHom
            (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom
          (HomogeneousLocalization.Away.isLocalizationElem
            (SymmetricAlgebra.ι_mem_grading_one s) (SymmetricAlgebra.ι_mem_grading_one m)) ∈
          y.asIdeal) from
    not_congr (Ideal.mem_comap
      (f := (CommRingCat.ofHom
        (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom))]
  have hte : (CommRingCat.ofHom
        (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom).hom
      (HomogeneousLocalization.Away.isLocalizationElem
        (SymmetricAlgebra.ι_mem_grading_one s) (SymmetricAlgebra.ι_mem_grading_one m)) =
      Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M s - 1})
        (SymmetricAlgebra.ι R M m) := by
    rw [← frac_eq_isLocalizationElem (R := R) s m]
    have hmk := symmetricAlgebraChartEquiv_mk (R := R) s m
    rw [← hmk]
    exact AlgEquiv.symm_apply_apply _ _
  rw [hte]

end HodgeAtoms.Stack

