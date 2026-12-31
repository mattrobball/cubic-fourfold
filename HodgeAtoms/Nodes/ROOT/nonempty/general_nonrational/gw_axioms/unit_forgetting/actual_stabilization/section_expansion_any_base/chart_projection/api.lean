module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_charts

public section

open AlgebraicGeometry CategoryTheory
open scoped SymmetricAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The affine chart obtained by setting the linear form `s` equal to one lies over
`Spec R` via the scalar map of the quotient algebra. -/
theorem symmetricAlgebraChartIsoSpec_inv_proj
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (s : M) :
    (symmetricAlgebraChartIsoSpec (R := R) s).inv ≫
      (Proj.basicOpen (SymmetricAlgebra.grading R M) (SymmetricAlgebra.ι R M s)).ι ≫
        Proj.toSpecZero (SymmetricAlgebra.grading R M) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra.grading R M 0))) =
    Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M ⧸
      Ideal.span {SymmetricAlgebra.ι R M s - 1}))) := by
  let f := SymmetricAlgebra.ι R M s
  let A := HomogeneousLocalization.Away (SymmetricAlgebra.grading R M) f
  let e := symmetricAlgebraChartEquiv (R := R) s
  unfold symmetricAlgebraChartIsoSpec
  rw [Iso.trans_inv, Category.assoc, Proj.basicOpenIsoSpec_inv_ι_assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r => e.symm.commutes r))

end HodgeAtoms.Stack
