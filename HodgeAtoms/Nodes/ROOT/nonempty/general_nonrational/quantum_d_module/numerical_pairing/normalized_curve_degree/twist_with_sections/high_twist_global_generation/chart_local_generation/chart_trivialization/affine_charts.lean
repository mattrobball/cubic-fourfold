module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Ideal

public section

open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Standard affine charts of a closed subscheme of `ℙᴺ_ℂ = Proj ℂ[x₀,…,x_N]`: for a closed
immersion `i : X ⟶ ℙᴺ_ℂ`, each preimage `Xⱼ = i⁻¹(D₊(xⱼ))` is an affine open of `X` with
Noetherian ring of sections, and the `Xⱼ` cover `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.affine_charts"]
theorem closedImmersion_proj_mvPolynomial_affine_charts (N : ℕ) (X : Scheme)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion i] :
    (∀ j : Fin (N + 1), IsAffineOpen
      (i ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        (MvPolynomial.X j))) ∧
    (∀ j : Fin (N + 1), IsNoetherianRing
      Γ(X, i ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        (MvPolynomial.X j))) ∧
    ⨆ j : Fin (N + 1),
      i ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
        (MvPolynomial.X j) = ⊤ := by
  set 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  have hX (j : Fin (N + 1)) : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ∈ 𝒜 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ j)
  have hU (j : Fin (N + 1)) : IsAffineOpen (Proj.basicOpen 𝒜 (MvPolynomial.X j)) :=
    Proj.isAffineOpen_basicOpen 𝒜 _ (hX j) Nat.one_pos
  -- the degree-zero part `𝒜 0 = ℂ` is Noetherian
  have h0 : IsNoetherianRing ↥(𝒜 0) := by
    let g : ℂ →+* ↥(𝒜 0) :=
      { toFun c := ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
        map_one' := Subtype.ext MvPolynomial.C_1
        map_mul' a b := Subtype.ext MvPolynomial.C_mul
        map_zero' := Subtype.ext MvPolynomial.C_0
        map_add' a b := Subtype.ext MvPolynomial.C_add }
    refine isNoetherianRing_of_surjective ℂ _ g ?_
    rintro ⟨p, hp⟩
    refine ⟨p.coeff 0, Subtype.ext ?_⟩
    have h : p.totalDegree = 0 :=
      Nat.le_zero.mp ((MvPolynomial.mem_homogeneousSubmodule _ _).mp hp).totalDegree_le
    exact ((MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp h).symm
  -- `ℂ[x₀,…,x_N]` is of finite type over `𝒜 0`
  have hft : Algebra.FiniteType ↥(𝒜 0) (MvPolynomial (Fin (N + 1)) ℂ) := by
    refine ⟨⟨Finset.univ.image MvPolynomial.X, ?_⟩⟩
    rw [eq_top_iff]
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact Subalgebra.algebraMap_mem _
        (⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩ : ↥(𝒜 0))
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p j hp =>
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (by simp))
  refine ⟨fun j => (hU j).preimage i, fun j => ?_, ?_⟩
  · -- `Γ(X, Xⱼ)` is a quotient of the Noetherian ring `(A_{xⱼ})₀`
    have : Algebra.FiniteType ↥(𝒜 0) (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j)) :=
      HomogeneousLocalization.Away.finiteType _ 1 (hX j)
    have : IsNoetherianRing (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j)) :=
      Algebra.FiniteType.isNoetherianRing ↥(𝒜 0) _
    refine isNoetherianRing_of_surjective
      (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j)) _
      ((Proj.basicOpenIsoAway 𝒜 _ (hX j) Nat.one_pos).hom ≫
        i.app (Proj.basicOpen 𝒜 (MvPolynomial.X j))).hom ?_
    rw [CommRingCat.hom_comp, RingHom.coe_comp]
    exact (i.app_surjective _ (hU j)).comp
      (Proj.basicOpenIsoAway 𝒜 _ (hX j) Nat.one_pos).commRingCatIsoToRingEquiv.surjective
  · -- the charts cover: the `D₊(xⱼ)` cover `ℙᴺ`
    have hcov : ⨆ j : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊤ := by
      apply Proj.iSup_basicOpen_eq_top
      intro p hp
      have h0 : GradedRing.proj 𝒜 0 p = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff _ _).mp hp
      have hc : p.coeff 0 = 0 := by
        have := congrArg (fun p => p.coeff 0) h0
        rw [GradedRing.proj_apply] at this
        erw [MvPolynomial.decomposition.decompose'_apply,
          MvPolynomial.coeff_homogeneousComponent] at this
        simpa using this
      rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
      intro m hm
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact (MvPolynomial.mem_support_iff.mp hm) hc
      obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp hm0
      exact ⟨j, Set.mem_univ _, hj⟩
    rw [← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
