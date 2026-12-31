module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ordinary localization conclusion for a containment of standard opens in Proj.
The natural grading on `MvPolynomial (Fin 6) ℂ` is the nonnegative part of its
standard total-degree `ℤ`-grading. -/
@[blueprint "def.associated_graded_module_sheaf_on_proj.standard_open_restriction.proj_open_inclusion_denominator_unit"]
theorem proj_open_inclusion_denominator_unit
    (g h : MvPolynomial (Fin 6) ℂ) (m n : ℕ)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ m)
    (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ n)
    (_hm : 0 < m) (hn : 0 < n)
    (hsub : Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) h ≤
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) g) :
    IsUnit (algebraMap (MvPolynomial (Fin 6) ℂ) (Localization.Away h) g) := by
  rw [← PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := h) (g := g)]
  intro p hp
  have hhp : h ∉ p.asIdeal := hp
  by_contra hgp
  have hgp' : g ∈ p.asIdeal := not_not.mp hgp
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hhom : SetLike.IsHomogeneousElem 𝒜 h := ⟨n, hh⟩
  have hghom : SetLike.IsHomogeneousElem 𝒜 g := ⟨m, hg⟩
  have hprime := Ideal.IsPrime.homogeneousCore (𝒜 := 𝒜) p.isPrime
  have hhq : h ∉ (p.asIdeal.homogeneousCore 𝒜).toIdeal := fun hmem =>
    hhp (Ideal.toIdeal_homogeneousCore_le 𝒜 _ hmem)
  have hgq : g ∈ (p.asIdeal.homogeneousCore 𝒜).toIdeal :=
    Ideal.mem_homogeneousCore_of_homogeneous_of_mem hghom hgp'
  have hirr : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (p.asIdeal.homogeneousCore 𝒜).toIdeal := by
    intro hle
    apply hhq
    apply hle
    show h ∈ HomogeneousIdeal.irrelevant 𝒜
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hh (Nat.pos_iff_ne_zero.mp hn)]
  let x : Proj 𝒜 := (⟨p.asIdeal.homogeneousCore 𝒜, hprime, hirr⟩ : ProjectiveSpectrum 𝒜)
  have h1 : x ∈ Proj.basicOpen 𝒜 h := hhq
  exact (hsub h1) hgq

end HodgeAtoms
