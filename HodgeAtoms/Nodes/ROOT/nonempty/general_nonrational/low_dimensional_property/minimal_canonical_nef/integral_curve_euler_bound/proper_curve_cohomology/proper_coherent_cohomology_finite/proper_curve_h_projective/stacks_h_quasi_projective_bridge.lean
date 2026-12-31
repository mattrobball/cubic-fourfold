module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.AlgebraicGeometry.HQuasiProjectiveDimensionOne.Basic
import StacksFrontier.AlgebraicGeometry.Blowup.ProjBaseChangeGlobal
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

open scoped TensorProduct in
private theorem projOverFieldIsoGen (n : ℕ) (R k : Type u) [CommRing R] [CommRing k]
    [Algebra R k] (hterm : Limits.IsTerminal (Spec (.of R))) :
    ∃ e : Limits.pullback (Limits.terminal.from (Spec (.of k)))
            (Limits.terminal.from
              (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) ≅
        AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k),
      e.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) =
        Limits.pullback.fst (Limits.terminal.from (Spec (.of k)))
          (Limits.terminal.from
            (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let eAlg : k ⊗[R] MvPolynomial (Fin (n + 1)) R →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
    Algebra.TensorProduct.lift (Algebra.ofId k _)
      (MvPolynomial.aeval (R := R) (S₁ := MvPolynomial (Fin (n + 1)) k) MvPolynomial.X)
      (fun _ _ => Commute.all _ _)
  let e'Alg : MvPolynomial (Fin (n + 1)) k →ₐ[k] k ⊗[R] MvPolynomial (Fin (n + 1)) R :=
    MvPolynomial.aeval (R := k) (fun i => (1 : k) ⊗ₜ[R] MvPolynomial.X i)
  have he_map : ∀ {d x}, x ∈ Stacks.ProjBaseChange.grading 𝒜 k d → eAlg x ∈ ℬ d := by
    intro d x hx
    change x ∈ LinearMap.range (LinearMap.lTensor k (𝒜 d).subtype) at hx
    rcases hx with ⟨y, rfl⟩
    induction y using TensorProduct.inductionOn with
    | tmul c p =>
      change eAlg (c ⊗ₜ[R] (p : MvPolynomial (Fin (n + 1)) R)) ∈ ℬ d
      have hval : eAlg (c ⊗ₜ[R] (p : MvPolynomial (Fin (n + 1)) R)) =
          MvPolynomial.C c * MvPolynomial.map (algebraMap R k) p := by
        simp only [eAlg, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
          MvPolynomial.algebraMap_eq]
        congr 1
        induction p.1 using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.map_C]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p₁ i h₁ => simp [map_mul, h₁]
      rw [hval]
      have hp : MvPolynomial.IsHomogeneous (MvPolynomial.map (algebraMap R k) p.1) d :=
        p.2.map (algebraMap R k)
      have hc : MvPolynomial.IsHomogeneous (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) k) 0 :=
        MvPolynomial.isHomogeneous_C _ c
      simpa [ℬ, MvPolynomial.mem_homogeneousSubmodule] using hc.mul hp
    | add y₁ y₂ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
  have he'_map : ∀ {d x}, x ∈ ℬ d → e'Alg x ∈ Stacks.ProjBaseChange.grading 𝒜 k d := by
    intro d x hx
    rw [MvPolynomial.as_sum x, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hterm_m : e'Alg (MvPolynomial.monomial m (x.coeff m)) =
        (x.coeff m) ⊗ₜ[R] (MvPolynomial.monomial m (1 : R)) := by
      rw [MvPolynomial.monomial_eq, map_mul]
      change e'Alg (MvPolynomial.C (x.coeff m)) * e'Alg (∏ i ∈ m.support, MvPolynomial.X i ^ m i) = _
      rw [map_prod]
      simp only [e'Alg, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply,
        MvPolynomial.aeval_X, map_pow]
      have hprod : ∏ i ∈ m.support, ((1 : k) ⊗ₜ[R] MvPolynomial.X i) ^ m i =
          (1 : k) ⊗ₜ[R] (∏ i ∈ m.support, (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ m i) := by
        induction m.support using Finset.induction_on with
        | empty => simp [Algebra.TensorProduct.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
          have hpow : ∀ r : ℕ, ((1 : k) ⊗ₜ[R] (MvPolynomial.X a : MvPolynomial (Fin (n + 1)) R)) ^ r =
              (1 : k) ⊗ₜ[R] (MvPolynomial.X a ^ r) := by
            intro r; induction r with
            | zero => simp [Algebra.TensorProduct.one_def]
            | succ r ihr => simp [pow_succ, ihr]
          rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hprod, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, MvPolynomial.monomial_eq]
      simp [Finsupp.prod]
    rw [hterm_m]
    refine ⟨x.coeff m ⊗ₜ[R] ⟨MvPolynomial.monomial m (1 : R), ?_⟩, rfl⟩
    exact MvPolynomial.isHomogeneous_monomial (1 : R)
      (by rw [Finsupp.degree_eq_weight_one]; exact hx (MvPolynomial.mem_support_iff.mp hm))
  let e : Stacks.ProjBaseChange.grading 𝒜 k →+*ᵍ ℬ :=
    { toRingHom := eAlg.toRingHom, map_mem := @he_map }
  let e' : ℬ →+*ᵍ Stacks.ProjBaseChange.grading 𝒜 k :=
    { toRingHom := e'Alg.toRingHom, map_mem := @he'_map }
  have hee' : e.comp e' = GradedRingHom.id ℬ := by
    apply GradedRingHom.ext
    intro p
    change eAlg (e'Alg p) = p
    have hcomp : eAlg.comp e'Alg = AlgHom.id k (MvPolynomial (Fin (n + 1)) k) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [eAlg, e'Alg]
    exact AlgHom.congr_fun hcomp p
  have he'e : e'.comp e = GradedRingHom.id (Stacks.ProjBaseChange.grading 𝒜 k) := by
    apply GradedRingHom.ext
    intro x
    change e'Alg (eAlg x) = x
    have hcomp : e'Alg.comp eAlg = AlgHom.id k (k ⊗[R] MvPolynomial (Fin (n + 1)) R) := by
      apply Algebra.TensorProduct.ext'
      intro c p
      change e'Alg (eAlg (c ⊗ₜ[R] p)) = c ⊗ₜ[R] p
      simp only [eAlg, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_mul, e'Alg]
      have hp : MvPolynomial.aeval (fun i => (1 : k) ⊗ₜ[R] MvPolynomial.X i)
          (MvPolynomial.aeval (R := R) (S₁ := MvPolynomial (Fin (n + 1)) k) MvPolynomial.X p) =
          (1 : k) ⊗ₜ[R] p := by
        induction p using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply R k (MvPolynomial (Fin (n + 1)) k),
            AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
            Algebra.algebraMap_self, RingHom.id_apply,
            ← mul_one (algebraMap R k a), ← Algebra.smul_def, TensorProduct.smul_tmul,
            Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂, TensorProduct.tmul_add]
        | mul_X p₁ i h₁ => simp [map_mul, h₁]
      rw [hp, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp
    exact AlgHom.congr_fun hcomp x
  have hirrel : ∀ {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] {σ₁ σ₂ : Type u}
      [SetLike σ₁ A₁] [AddSubgroupClass σ₁ A₁] [SetLike σ₂ A₂] [AddSubgroupClass σ₂ A₂]
      {𝒜₁ : ℕ → σ₁} {𝒜₂ : ℕ → σ₂} [GradedRing 𝒜₁] [GradedRing 𝒜₂]
      (g : 𝒜₁ →+*ᵍ 𝒜₂) (g' : 𝒜₂ →+*ᵍ 𝒜₁), g.comp g' = GradedRingHom.id 𝒜₂ →
      HomogeneousIdeal.irrelevant 𝒜₂ ≤ HomogeneousIdeal.map g (HomogeneousIdeal.irrelevant 𝒜₁) := by
    intro A₁ A₂ _ _ σ₁ σ₂ _ _ _ _ 𝒜₁ 𝒜₂ _ _ g g' hgg'
    apply (HomogeneousIdeal.irrelevant_le _).2
    intro d hd x hx
    have hgx : g (g' x) = x := congrArg (fun φ : 𝒜₂ →+*ᵍ 𝒜₂ => φ x) hgg'
    rw [← hgx]
    exact Ideal.mem_map_of_mem g (HomogeneousIdeal.mem_irrelevant_of_mem _ hd (g'.map_mem hx))
  have he_irr := hirrel e e' hee'
  have he'_irr := hirrel e' e he'e
  let f : 𝒜 →+*ᵍ ℬ := e.comp (Stacks.ProjBaseChange.includeRight 𝒜 k)
  have hf_irr : HomogeneousIdeal.irrelevant ℬ ≤ HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜) := by
    apply (HomogeneousIdeal.irrelevant_le _).2
    intro d hd p hp
    have hsum : p = ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * f (MvPolynomial.monomial m (1 : R)) := by
      conv_lhs => rw [MvPolynomial.as_sum p]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hf_m : f (MvPolynomial.monomial m (1 : R)) =
          eAlg ((1 : k) ⊗ₜ[R] MvPolynomial.monomial m (1 : R)) := rfl
      rw [hf_m, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
      simp only [eAlg, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      congr 1
      simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X]
    rw [hsum]
    refine Ideal.sum_mem _ fun m hm => Ideal.mul_mem_left _ _ ?_
    refine Ideal.mem_map_of_mem f (HomogeneousIdeal.mem_irrelevant_of_mem _ hd ?_)
    exact MvPolynomial.isHomogeneous_monomial (1 : R)
      (by rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hm))
  have hpb := Stacks.ProjBaseChange.isPullback_map_of_baseChange 𝒜 k hf_irr he_irr he'_irr he'e hee' rfl
  let tIso : Spec (.of R) ≅ ⊤_ Scheme.{u} := hterm.uniqueUpToIso Limits.terminalIsTerminal
  have hpb2 : IsPullback
      (Proj.map e he_irr ≫ Proj.toSpecZero (Stacks.ProjBaseChange.grading 𝒜 k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Stacks.ProjBaseChange.grading 𝒜 k 0))))
      (Proj.map f hf_irr)
      (Limits.terminal.from (Spec (.of k)))
      (Limits.terminal.from (AlgebraicGeometry.Proj 𝒜)) := by
    have hfl := hpb.flip
    exact hfl.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) tIso
      (by simp) (by simp) (Limits.terminal.hom_ext _ _) (Limits.terminal.hom_ext _ _)
  let iso : Limits.pullback (Limits.terminal.from (Spec (.of k)))
      (Limits.terminal.from (AlgebraicGeometry.Proj 𝒜)) ≅ AlgebraicGeometry.Proj ℬ :=
    hpb2.isoPullback.symm
  refine ⟨iso, ?_⟩
  have hfst : iso.hom ≫ (Proj.map e he_irr ≫ Proj.toSpecZero (Stacks.ProjBaseChange.grading 𝒜 k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (Stacks.ProjBaseChange.grading 𝒜 k 0)))) =
      Limits.pullback.fst (Limits.terminal.from (Spec (.of k)))
        (Limits.terminal.from (AlgebraicGeometry.Proj 𝒜)) :=
    hpb2.isoPullback_inv_fst
  have hcomm : Proj.map e he_irr ≫ Proj.toSpecZero (Stacks.ProjBaseChange.grading 𝒜 k) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Stacks.ProjBaseChange.grading 𝒜 k 0))) =
      Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (ℬ 0))) := by
    rw [← Category.assoc, AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp]
    congr 2
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    apply Subtype.ext
    change eAlg (c ⊗ₜ[R] (1 : MvPolynomial (Fin (n + 1)) R)) = MvPolynomial.C c
    simp [eAlg]
  simpa [hcomm] using hfst

/-- Module-isolated pure-Mathlib bridge for Stacks Tag `0A25` (`separated_curve_h_quasi_projective`):
isolates `StacksFrontier` from `TauCeti` (avoids `Submodule.baseChange_pow` collision). -/
theorem stacks_separated_curve_h_quasi_projective
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
      IsImmersion j ∧
      j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) = f := by
  obtain ⟨n, i, hi, _, hif⟩ :=
    Stacks.HQuasiProjectiveDimensionOne.isHQuasiProjective_of_dimension_le_one f hdim
  let _ : Algebra (ULift.{u} ℤ) k := (Int.castRingHom k |>.comp ULift.ringEquiv.toRingHom).toAlgebra
  obtain ⟨e, he⟩ := projOverFieldIsoGen n (ULift.{u} ℤ) k
    AlgebraicGeometry.specULiftZIsTerminal
  let e' : Stacks.AlgebraicGeometry.projectiveSpaceOver.{u} n (Spec (.of k)) ≅
      AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) := e
  have he' : e'.hom ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) =
      (Stacks.AlgebraicGeometry.projectiveSpaceOver.{u} n (Spec (.of k)) ↘ Spec (.of k)) := he
  refine ⟨n, i ≫ e'.hom, inferInstance, ?_⟩
  rw [Category.assoc, he', hif]

end HodgeAtoms
