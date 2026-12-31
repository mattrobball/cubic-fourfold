module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
public import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

@[expose] public section

open CategoryTheory AlgebraicGeometry MvPolynomial CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety

universe u

@[blueprint "change.aeded9e7439d98e2ce234c54"]
theorem native_proj_smooth (k : Type u) [Field k] (n : ℕ) :
    Smooth
      (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom) := by
  have hMor : (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
      (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom) =
      AlgebraicGeometry.ProjectiveSpace.toSpec n k := by
    have h0 : AlgebraicGeometry.ProjectiveSpace.toSpec n k =
        Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousSubmodule (Fin (n + 1)) k 0))) := rfl
    rw [h0]
    congr 1
  haveI := HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension n k
  rw [hMor]
  exact SmoothOfRelativeDimension.smooth n (AlgebraicGeometry.ProjectiveSpace.toSpec n k)

@[blueprint "change.f60ece58e5bee348cf7b702c"]
theorem native_proj_projective (k : Type u) [Field k] (n : ℕ) :
    IsProjective
      (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
        (Scheme.Spec.mapIso
          (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom) := by
  have hMor : (Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
      (Scheme.Spec.mapIso (ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) k).toCommRingCatIso.op).symm.hom) =
      AlgebraicGeometry.ProjectiveSpace.toSpec n k := by
    have h0 : AlgebraicGeometry.ProjectiveSpace.toSpec n k =
        Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) k) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (homogeneousSubmodule (Fin (n + 1)) k 0))) := rfl
    rw [h0]
    congr 1
  let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) k))
  let b := Proj.projToSpec (Fin (n + 1)) (ULift.{u} ℤ)
  let baseIso : pullback a b ≅
      pullback (terminal.from (Spec (CommRingCat.of k)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)))) :=
    { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
      inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
        (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
      hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
      inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
  let projectiveIso : AlgebraicGeometry.ProjectiveSpace n k ≅
      _root_.ProjectiveSpace (Fin (n + 1)) (Spec (CommRingCat.of k)) :=
    Proj.projBaseChangeIso (Fin (n + 1)) (ULift.{u} ℤ) k ≪≫ baseIso
  have overBase : projectiveIso.hom ≫ ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of k)) =
      AlgebraicGeometry.ProjectiveSpace.toSpec n k := by
    dsimp only [projectiveIso, Iso.trans_hom, ProjectiveSpace.toBase]
    erw [Category.assoc, pullback.lift_fst, Category.comp_id, Proj.projBaseChangeIso_hom_fst]
    rfl
  exact ⟨⟨ProjectiveSpace.Presentation.mk n projectiveIso.hom (overBase.trans hMor.symm)⟩⟩

@[blueprint "change.bd33a7df42c9bac16b9d98ac"]
theorem native_proj_dimension (k : Type u) [Field k] (n : ℕ) :
    topologicalKrullDim (Proj (homogeneousSubmodule (Fin (n + 1)) k)) = n := by
  have hChartDim : topologicalKrullDim (Spec (.of (MvPolynomial (Fin n) k))) = (n : WithBot ℕ∞) := by
    rw [show topologicalKrullDim (Spec (.of (MvPolynomial (Fin n) k))) =
      ringKrullDim (MvPolynomial (Fin n) k) from
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _]
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
    simp
  have hEq : topologicalKrullDim (Proj (homogeneousSubmodule (Fin (n + 1)) k)) =
      ⨆ i : Fin (n + 1), topologicalKrullDim
        ((AlgebraicGeometry.ProjectiveSpace.affineOpenCover n k).openCover.X i) := by
    show topologicalKrullDim (AlgebraicGeometry.ProjectiveSpace n k) = _
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_iSup_openCover
      (AlgebraicGeometry.ProjectiveSpace.affineOpenCover n k).openCover
  have hSup : (⨆ i : Fin (n + 1), topologicalKrullDim
        ((AlgebraicGeometry.ProjectiveSpace.affineOpenCover n k).openCover.X i)) =
      (n : WithBot ℕ∞) := by
    have hEach : ∀ i : Fin (n + 1), topologicalKrullDim
        ((AlgebraicGeometry.ProjectiveSpace.affineOpenCover n k).openCover.X i) =
        (n : WithBot ℕ∞) := fun i => hChartDim
    rw [iSup_congr hEach]
    exact iSup_const
  exact hEq.trans hSup

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety
