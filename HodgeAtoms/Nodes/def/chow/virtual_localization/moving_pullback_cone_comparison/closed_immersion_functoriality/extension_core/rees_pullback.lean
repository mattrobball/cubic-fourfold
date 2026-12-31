module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- A smooth affine change of ambient ring induces a Cartesian Rees chart preserving the parameter and the constants. -/
theorem coneSpecialization_reesPullback {R S : CommRingCat.{0}} (f : R ⟶ S)
    (hf : Smooth (Spec.map f)) (I : Ideal R) (J : Ideal S) (e : I.map f.hom = J) :
    ∃ k : CommRingCat.of I.extendedReesAlgebra ⟶ CommRingCat.of J.extendedReesAlgebra,
      IsPullback (Spec.map k) (Spec.map (CommRingCat.ofHom (algebraMap S J.extendedReesAlgebra)))
        (Spec.map (CommRingCat.ofHom (algebraMap R I.extendedReesAlgebra))) (Spec.map f) ∧ k (tInv I) = tInv J ∧
      ∀ r : R, k (algebraMap R I.extendedReesAlgebra r) =
        algebraMap S J.extendedReesAlgebra (f r) := by
  obtain ⟨k, hk, ht⟩ := exists_extendedRees_isPullback f
    (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map f))) I J e.symm
  refine ⟨k, hk, ht, ?_⟩
  have hring : CommRingCat.ofHom (algebraMap R I.extendedReesAlgebra) ≫ k =
      f ≫ CommRingCat.ofHom (algebraMap S J.extendedReesAlgebra) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    exact hk.w
  intro r
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hring) r


end HodgeAtoms.Stack
