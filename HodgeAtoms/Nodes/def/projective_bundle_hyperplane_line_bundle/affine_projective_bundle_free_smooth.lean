module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«change».«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

public section
open AlgebraicGeometry CategoryTheory SymmetricAlgebra
open scoped ProjectiveSpace
universe u
namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "affine_projective_bundle_free_smooth"]
theorem affineProjectiveBundle_free_smooth (R : Type u) [CommRing R]
    (r : ℕ) (hr : 1 ≤ r) :
    SmoothOfRelativeDimension (r - 1)
      (AlgebraicGeometry.affineProjectiveBundle.π R (ULift.{u} (Fin r) → R)) := by
  set M := (ULift.{u} (Fin r) → R) with hM
  have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have eIdx : ULift.{u} (Fin r) ≃ Fin ((r - 1) + 1) :=
    Equiv.ulift.trans (Equiv.cast (congrArg Fin hr_eq)).symm
  let bULift : Module.Basis (ULift.{u} (Fin r)) R M := Pi.basisFun R (ULift.{u} (Fin r))
  let b : Module.Basis (Fin ((r - 1) + 1)) R M := bULift.reindex eIdx
  let eAlg : SymmetricAlgebra R M ≃ₐ[R] MvPolynomial (Fin ((r - 1) + 1)) R :=
    SymmetricAlgebra.equivMvPolynomial b
  let f : (grading R M) →+*ᵍ
      (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) :=
    { toRingHom := eAlg.toRingEquiv.toRingHom,
      map_mem := by
        intro n x hx
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b n x).mpr hx }
  let g : (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) →+*ᵍ
      (grading R M) :=
    { toRingHom := eAlg.symm.toRingEquiv.toRingHom,
      map_mem := by
        intro n x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx
        have hx' : (eAlg (eAlg.symm x)).IsHomogeneous n := by simpa using hx
        exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b n (eAlg.symm x)).mp hx' }
  have hfg : Function.RightInverse g f := fun y => eAlg.apply_symm_apply y
  have hgf : Function.LeftInverse g f := fun x => eAlg.symm_apply_apply x
  let eIso : Proj (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) ≅
      Proj (grading R M) := Proj.mapIso f g hfg hgf
  have heHom : eIso.hom = Proj.map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) :=
    Proj.mapIso_hom f g hfg hgf
  have heInv : eIso.inv = Proj.map g (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) :=
    Proj.mapIso_inv f g hfg hgf
  have hzero : f.gradedZeroRingHom.comp (SymmetricAlgebra.gradingZeroEquiv R M).toRingHom =
      algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R 0) := by
    apply RingHom.ext
    intro r0
    apply Subtype.ext
    simp [f, SymmetricAlgebra.gradingZeroEquiv, eAlg.commutes]
  have hzero' : g.gradedZeroRingHom.comp (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R 0)) =
      (SymmetricAlgebra.gradingZeroEquiv R M).toRingHom := by
    apply RingHom.ext
    intro r0
    apply Subtype.ext
    simp only [RingHom.comp_apply, GradedRingHom.gradedZeroRingHom_apply_coe, g]
    simp [SymmetricAlgebra.gradingZeroEquiv]
    exact eAlg.symm.commutes r0
  have hw : eIso.hom ≫ AlgebraicGeometry.affineProjectiveBundle.π R M =
      AlgebraicGeometry.ProjectiveSpace.toSpec (r - 1) R := by
    calc eIso.hom ≫ AlgebraicGeometry.affineProjectiveBundle.π R M
        = (Proj.map f (HomogeneousIdeal.irrelevant_le_map_of_surjective f hfg.surjective) ≫
            Proj.toSpecZero (grading R M) ≫
            Spec.map (SymmetricAlgebra.gradingZeroEquiv R M).toCommRingCatIso.hom) := by
          rw [heHom, AlgebraicGeometry.affineProjectiveBundle.π]
      _ = (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) ≫
            Spec.map (CommRingCat.ofHom (f.gradedZeroRingHom)) ≫
            Spec.map (SymmetricAlgebra.gradingZeroEquiv R M).toCommRingCatIso.hom) := by
          rw [← Category.assoc, AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc]
      _ = (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) ≫
            Spec.map (CommRingCat.ofHom (f.gradedZeroRingHom.comp (SymmetricAlgebra.gradingZeroEquiv R M).toRingHom))) := by
          simp [Spec.map_comp, RingEquiv.toCommRingCatIso_hom]
      _ = (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R 0)))) := by
          rw [hzero]
      _ = AlgebraicGeometry.ProjectiveSpace.toSpec (r - 1) R := rfl
  have hw' : eIso.inv ≫ AlgebraicGeometry.ProjectiveSpace.toSpec (r - 1) R =
      AlgebraicGeometry.affineProjectiveBundle.π R M := by
    calc eIso.inv ≫ AlgebraicGeometry.ProjectiveSpace.toSpec (r - 1) R
        = (Proj.map g (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) ≫
            Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R 0)))) := by
          rw [heInv, AlgebraicGeometry.ProjectiveSpace.toSpec]
      _ = (Proj.toSpecZero (grading R M) ≫
            Spec.map (CommRingCat.ofHom (g.gradedZeroRingHom)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R 0)))) := by
          rw [← Category.assoc, AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc]
      _ = (Proj.toSpecZero (grading R M) ≫
            Spec.map (CommRingCat.ofHom (g.gradedZeroRingHom.comp (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((r - 1) + 1)) R 0))))) := by
          simp [Spec.map_comp]
      _ = (Proj.toSpecZero (grading R M) ≫
            Spec.map (CommRingCat.ofHom ((SymmetricAlgebra.gradingZeroEquiv R M).toRingHom))) := by
          rw [hzero']
      _ = AlgebraicGeometry.affineProjectiveBundle.π R M := rfl
  have hSmoothPspace : SmoothOfRelativeDimension (r - 1)
      (AlgebraicGeometry.ProjectiveSpace.toSpec (r - 1) R) :=
    HodgeAtoms.projectiveSpace_toSpec_smoothOfRelativeDimension (r - 1) R
  have hIsPullback : CategoryTheory.IsPullback eIso.inv
      (AlgebraicGeometry.affineProjectiveBundle.π R M)
      (AlgebraicGeometry.ProjectiveSpace.toSpec (r - 1) R) (𝟙 (Spec ↧R)) :=
    CategoryTheory.IsPullback.of_horiz_isIso (CategoryTheory.CommSq.mk (by simp [hw']))
  exact (CategoryTheory.MorphismProperty.of_isPullback hIsPullback) hSmoothPspace
