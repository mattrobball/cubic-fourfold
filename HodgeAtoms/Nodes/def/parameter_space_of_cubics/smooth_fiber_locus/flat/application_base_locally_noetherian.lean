module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.projective_space_of_forms.old_form
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

open AlgebraicGeometry CategoryTheory

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.application_base_locally_noetherian"]
theorem «def.parameter_space_of_cubics.smooth_fiber_locus.flat.application_base_locally_noetherian» :
    IsLocallyNoetherian «def.parameter_space_of_cubics.projective_space_of_forms».left := by
  classical
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let M := V →ₗ[ℂ] ℂ
  let S := SymmetricAlgebra ℂ M
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ M
  let h𝒜 : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ M
  have hVfinite : Module.Finite ℂ V :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin 6) ℂ 3)
  let hMfinite : Module.Finite ℂ M :=
    @Module.dual_finite ℂ V inferInstance inferInstance inferInstance hVfinite inferInstance
  have hSfinite : Algebra.FiniteType ℂ S := by
    refine ⟨?_⟩
    obtain ⟨s, hs⟩ := hMfinite.fg_top
    refine ⟨s.image (SymmetricAlgebra.ι ℂ M), ?_⟩
    apply eq_top_iff.mpr
    intro x hxTop
    clear hxTop
    induction x using SymmetricAlgebra.induction with
    | algebraMap r =>
        exact (Algebra.adjoin ℂ (↑(s.image (SymmetricAlgebra.ι ℂ M)) : Set S)).algebraMap_mem r
    | ι x =>
        have hx : x ∈ Submodule.span ℂ (↑s : Set M) := by
          rw [hs]
          trivial
        refine Submodule.span_induction
          (p := fun y _ => SymmetricAlgebra.ι ℂ M y ∈
            Algebra.adjoin ℂ (↑(s.image (SymmetricAlgebra.ι ℂ M)) : Set S))
          ?_ ?_ ?_ ?_ hx
        · intro y hy
          apply Algebra.subset_adjoin
          simp only [Finset.coe_image]
          exact ⟨y, hy, rfl⟩
        · simp
        · intro y z _ _ hy hz
          simpa using (Algebra.adjoin ℂ
            (↑(s.image (SymmetricAlgebra.ι ℂ M)) : Set S)).add_mem hy hz
        · intro c y _ hy
          simpa using (Algebra.adjoin ℂ
            (↑(s.image (SymmetricAlgebra.ι ℂ M)) : Set S)).smul_mem hy c
    | mul x y hx hy => exact mul_mem hx hy
    | add x y hx hy => exact add_mem hx hy
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  change IsLocallyNoetherian PV.left
  have hPVlft : LocallyOfFiniteType PV.hom := by
    rw [show PV = _ from projectiveSpaceOfForms_eq_toSpecZero]
    dsimp only [Over.mk_hom]
    refine MorphismProperty.comp_mem @LocallyOfFiniteType _ _ ?_ ?_
    · let htower : IsScalarTower ℂ (𝒜 0) S :=
        IsScalarTower.of_algebraMap_eq (R := ℂ) (S := 𝒜 0) (A := S) fun _ => rfl
      let hft : Algebra.FiniteType (𝒜 0) S :=
        @Algebra.FiniteType.of_restrictScalars_finiteType
          ℂ (𝒜 0) S inferInstance inferInstance inferInstance inferInstance inferInstance
          inferInstance htower hSfinite
      infer_instance
    · let e := TauCeti.SymmetricAlgebra.homogeneousSubmoduleZeroEquiv ℂ M
      let hfinite : Module.Finite ℂ (𝒜 0) :=
        Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
      exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp
        ((IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfinite)) |>.2
  let hSpecNoeth : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := inferInstance
  exact @LocallyOfFiniteType.isLocallyNoetherian _ _ PV.hom hPVlft hSpecNoeth
