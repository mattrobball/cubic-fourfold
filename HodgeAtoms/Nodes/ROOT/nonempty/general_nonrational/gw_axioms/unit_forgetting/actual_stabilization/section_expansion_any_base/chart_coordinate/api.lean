module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped SymmetricAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The inverse chart isomorphism composed with the inclusion of the basic open set is
`Spec` of the ring map inverse to the chart equivalence, followed by `awayι`. -/
theorem symmetricAlgebraChartIsoSpec_inv_comp_ι {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] (s : M) :
    (symmetricAlgebraChartIsoSpec (R := R) s).inv ≫
      (Proj.basicOpen (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M s)).ι =
    Spec.map (CommRingCat.ofHom
      (symmetricAlgebraChartEquiv (R := R) s).symm.toRingEquiv.toRingHom) ≫
      Proj.awayι (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M s)
        (SymmetricAlgebra.ι_mem_grading_one s) zero_lt_one := by
  let f := SymmetricAlgebra.ι R M s
  let hmem : f ∈ SymmetricAlgebra.grading R M 1 := SymmetricAlgebra.ι_mem_grading_one s
  let e := symmetricAlgebraChartEquiv (R := R) s
  unfold symmetricAlgebraChartIsoSpec
  rw [Iso.trans_inv, Category.assoc, Proj.basicOpenIsoSpec_inv_ι,
    CategoryTheory.Functor.mapIso_inv, CategoryTheory.Iso.op_inv,
    RingEquiv.toCommRingCatIso_inv]
  rfl

/-- The chart equivalence sends the class of `ι m` to the dehomogenized fraction `m / s`. -/
theorem symmetricAlgebraChartEquiv_mk {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (s m : M) :
    symmetricAlgebraChartEquiv (R := R) s
        (Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M s - 1})
          (SymmetricAlgebra.ι R M m)) =
      SymmetricAlgebra.frac (SymmetricAlgebra.ι R M s) s rfl m := by
  have h : symmetricAlgebraChartEquiv (R := R) s
        (Ideal.Quotient.mk (Ideal.span {SymmetricAlgebra.ι R M s - 1})
          (SymmetricAlgebra.ι R M m)) =
      SymmetricAlgebra.dehom (SymmetricAlgebra.ι R M s) s rfl (SymmetricAlgebra.ι R M m) := rfl
  rw [h, SymmetricAlgebra.dehom_ι]

/-- The fraction `m / s` in the chart is the element whose localization is used in
`awayι_preimage_basicOpen`. -/
theorem frac_eq_isLocalizationElem {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (s m : M) :
    SymmetricAlgebra.frac (SymmetricAlgebra.ι R M s) s rfl m =
      HomogeneousLocalization.Away.isLocalizationElem
        (SymmetricAlgebra.ι_mem_grading_one s) (SymmetricAlgebra.ι_mem_grading_one m) := by
  apply HomogeneousLocalization.val_injective
  rw [SymmetricAlgebra.val_frac, HomogeneousLocalization.Away.val_mk]
  simp only [pow_one]

end HodgeAtoms.Stack

