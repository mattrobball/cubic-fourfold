module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_sum

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

variable {Q : StackInGroupoids.{0}}
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- A finite locally free module in degree minus one is a perfect
two-term complex, without any constancy assumption on its rank. -/
theorem bigJFixed_shift_perfect (hQ : IsDeligneMumford Q)
    (A : DifferentialStackModules Q) (ha : Vec[Q] A) :
    PerfectAmplitudeComplex Q hQ ((singleFunctor _ (-1)).obj A) := by
  let S := CochainComplex.singleFunctor (DifferentialStackModules Q) (-1)
  apply perfectAmplitudeComplex_of_twoTerm hQ (S.obj A) (by unfold S; infer_instance)
    ((S.obj A).isStrictlyLE_of_le (-1) 0 (by decide))
  rintro n (rfl | rfl)
  · let e : (S.obj A).X (-1) ≅ A := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) A
    exact ⟨(SheafOfModules.isLocallyFree (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor))).prop_of_iso e.symm ha.1,
      (SheafOfModules.isFinitePresentation.{1,1,1} (ringCatSheaf (structureSheafCommRing Q.toSchPseudofunctor))).prop_of_iso e.symm ha.2⟩
  · exact isFiniteLocallyFree_of_isZero.{1,1,1}
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) A 0 (by decide))

end HodgeAtoms.Stack
