module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Data.Complex.Basic
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDifferenceLiftUniqueness
public import StacksFrontier.AlgebraicGeometry.Conormal.SquareFlatIso
public import StacksFrontier.AlgebraicGeometry.Conormal.SequenceExact
public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.spine_zero_bound_degree
import StacksFrontier.Algebra.TrivSqZeroExtKernel
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SquareZeroQuotientImmersion
import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyInfinitesimalAutomorphisms
import StacksFrontier.Deformation.Examples.Geometric.SchemeDeformationConormal

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry MonoidalCategory
open Stacks.Thickenings Stacks.RingedSpaceModuleAdjunction
open Stacks.AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))
local notation "red" => Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

attribute [local instance] Stacks.Deformation.Examples.residueSpecMap_isClosedImmersion

/-- The defining ideal of a flat deformation over the dual numbers has square
zero, and its conormal sheaf is the structure sheaf. -/
theorem seidelDualConormalUnit {P Q : Scheme.{0}} (i : P ⟶ Q) [IsClosedImmersion i]
    (p : P ⟶ S) (q : Q ⟶ D) [Flat q] (sq : IsPullback i p q red) :
    i.ker ^ 2 = ⊥ ∧ Nonempty (Stacks.Conormal.conormalSheaf i ≅ 𝟙_ P.Modules) := by
  have hredCI : IsClosedImmersion red :=
    IsClosedImmersion.spec_of_surjective _ Stacks.TrivSqZeroExt.surjective_fstHom
  have hredker : (Scheme.Hom.ker red) ^ 2 = ⊥ := by
    rw [Stacks.AlgebraicGeometry.ker_pow_eq_bot_iff_of_isAffine]
    apply Stacks.Smooth.ker_specMap_appTop_pow_eq_bot
    rw [pow_two]
    exact Stacks.TrivSqZeroExt.ker_fstHom_mul_self_eq_bot
  have hker : i.ker ^ 2 = ⊥ :=
    Stacks.Thickenings.ker_pow_eq_bot_of_isPullback sq hredCI hredker
  have hres : Stacks.Deformation.Examples.residueSpecMap
        (Stacks.Deformation.artinianDualNumbers ℂ ℂ) = red ≫
        (Stacks.AlgebraicGeometry.dualNumberSpecIso ℂ).hom :=
    Stacks.AlgebraicGeometry.residueSpecMap_artinianDualNumbers ℂ
  have ht : IsPullback red (𝟙 S) (Stacks.AlgebraicGeometry.dualNumberSpecIso ℂ).hom
      (Stacks.Deformation.Examples.residueSpecMap
        (Stacks.Deformation.artinianDualNumbers ℂ ℂ)) :=
    IsPullback.of_vert_isIso_mono ⟨by rw [hres]; simp⟩
  have hsq' : IsPullback i p
      (q ≫ (Stacks.AlgebraicGeometry.dualNumberSpecIso ℂ).hom)
      (Stacks.Deformation.Examples.residueSpecMap
        (Stacks.Deformation.artinianDualNumbers ℂ ℂ)) := by
    have h := sq.paste_vert ht
    simpa only [Category.comp_id] using h
  haveI hiso : IsIso (Stacks.Immersion.immersionConormalSheafMap i
      (Stacks.Deformation.Examples.residueSpecMap
        (Stacks.Deformation.artinianDualNumbers ℂ ℂ)) p
      (q ≫ (Stacks.AlgebraicGeometry.dualNumberSpecIso ℂ).hom)
      (Stacks.Immersion.toShHom_square hsq'.w)) :=
    Stacks.Immersion.isIso_immersionConormalSheafMap_of_flat i _ p _ hsq'
  have hunit := Stacks.Deformation.Examples.dualNumbersResidueConormalIsoUnit
    (Λ := ℂ) (k := ℂ)
  refine ⟨hker, ⟨?_⟩⟩
  exact (asIso (Stacks.Immersion.immersionConormalSheafMap i _ p _
      (Stacks.Immersion.toShHom_square hsq'.w))).symm.trans
    (((modulePullback p.toLRSHom.toShHom).mapIso hunit).trans
      (Scheme.Modules.pullbackObjUnitIso p))

end HodgeAtoms
