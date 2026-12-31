module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_surjective.projective_space_to_spec_surjective
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

public section

open AlgebraicGeometry CategoryTheory SymmetricAlgebra

universe u

namespace HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a commutative ring `R` and a free `R`-module `M` with a finite nonempty basis, the
affine projective bundle projection `affineProjectiveBundle.π R M : P(M) ⟶ Spec R` is
surjective: under the graded isomorphism `Sym M ≅ R[X₀, …, Xₙ]` it is the structure morphism
of projective space. -/
@[blueprint "affine_projective_bundle_free_surjective"]
theorem affineProjectiveBundle_free_surjective {R : Type u} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M]
    {ι : Type u} [Finite ι] [Nonempty ι] (b : Module.Basis ι R M) :
    Surjective (affineProjectiveBundle.π R M) := by
  set k := Nat.card ι with hkdef
  have hk : 1 ≤ k := Nat.card_pos
  have hr_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  let eIdx : ι ≃ Fin ((k - 1) + 1) :=
    (Finite.equivFinOfCardEq (α := ι) (n := k) rfl).trans (Equiv.cast (congrArg Fin hr_eq.symm))
  let b' : Module.Basis (Fin ((k - 1) + 1)) R M := b.reindex eIdx
  let eAlg : SymmetricAlgebra R M ≃ₐ[R] MvPolynomial (Fin ((k - 1) + 1)) R :=
    SymmetricAlgebra.equivMvPolynomial b'
  let f : (grading R M) →+*ᵍ
      (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R) :=
    { toRingHom := eAlg.toRingEquiv.toRingHom,
      map_mem := by
        intro n x hx
        rw [MvPolynomial.mem_homogeneousSubmodule]
        exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b' n x).mpr hx }
  let g : (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R) →+*ᵍ
      (grading R M) :=
    { toRingHom := eAlg.symm.toRingEquiv.toRingHom,
      map_mem := by
        intro n x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx
        have hx' : (eAlg (eAlg.symm x)).IsHomogeneous n := by simpa using hx
        exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff R M b' n (eAlg.symm x)).mp hx' }
  have hfg : Function.RightInverse g f := fun y => eAlg.apply_symm_apply y
  have hgf : Function.LeftInverse g f := fun x => eAlg.symm_apply_apply x
  let eIso : Proj (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R) ≅
      Proj (grading R M) := Proj.mapIso f g hfg hgf
  have heInv : eIso.inv = Proj.map g (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) :=
    Proj.mapIso_inv f g hfg hgf
  have hzero' : g.gradedZeroRingHom.comp (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R 0)) =
      (SymmetricAlgebra.gradingZeroEquiv R M).toRingHom := by
    apply RingHom.ext
    intro r0
    apply Subtype.ext
    simp only [RingHom.comp_apply, GradedRingHom.gradedZeroRingHom_apply_coe, g]
    simp [SymmetricAlgebra.gradingZeroEquiv]
    exact eAlg.symm.commutes r0
  have hw' : eIso.inv ≫ ProjectiveSpace.toSpec (k - 1) R =
      affineProjectiveBundle.π R M := by
    calc eIso.inv ≫ ProjectiveSpace.toSpec (k - 1) R
        = (Proj.map g (HomogeneousIdeal.irrelevant_le_map_of_surjective g hgf.surjective) ≫
            Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R 0)))) := by
          rw [heInv, ProjectiveSpace.toSpec]
      _ = (Proj.toSpecZero (grading R M) ≫
            Spec.map (CommRingCat.ofHom (g.gradedZeroRingHom)) ≫
            Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R 0)))) := by
          rw [← Category.assoc, AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc]
      _ = (Proj.toSpecZero (grading R M) ≫
            Spec.map (CommRingCat.ofHom (g.gradedZeroRingHom.comp (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin ((k - 1) + 1)) R 0))))) := by
          simp [Spec.map_comp]
      _ = (Proj.toSpecZero (grading R M) ≫
            Spec.map (CommRingCat.ofHom ((SymmetricAlgebra.gradingZeroEquiv R M).toRingHom))) := by
          rw [hzero']
      _ = affineProjectiveBundle.π R M := rfl
  have hsurj : Surjective (ProjectiveSpace.toSpec (k - 1) R) :=
    projectiveSpace_toSpec_surjective (k - 1) R
  haveI := hsurj
  rw [← hw']
  infer_instance

end HodgeAtoms.Stack
