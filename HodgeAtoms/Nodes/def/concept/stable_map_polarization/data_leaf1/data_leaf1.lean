module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Invertibility of the degree-one Serre twist on standard projective space

On standard projective space, the degree-one homogeneous-local-fraction module sheaf is
invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On standard projective space, the degree-one homogeneous-local-fraction module sheaf is
invertible. This is the rank-one local-frame property of the canonical Serre twist. -/
@[blueprint "def.concept.stable_map_polarization.data_leaf1.data_leaf1"]
theorem standardProjectiveO1_isInvertible (N : ℕ) :
    TauCeti.SheafOfModules.IsInvertible
      (R := (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).ringCatSheaf)
      (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) 1) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  have hx : ∀ j : Fin (N + 1), MvPolynomial.X (R := ℂ) (σ := Fin (N + 1)) j ∈ 𝒜 1 :=
    fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X ℂ j)
  have hadj : Algebra.adjoin (𝒜 0)
      (Set.range (MvPolynomial.X (R := ℂ) (σ := Fin (N + 1)))) = ⊤ := by
    rw [eq_top_iff]
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a =>
        exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,
          (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_C (Fin (N + 1)) a)⟩ : 𝒜 0)
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | mul_X p n hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨n, rfl⟩)
  have hcover := Proj.iSup_basicOpen_eq_top' 𝒜
    (MvPolynomial.X (R := ℂ) (σ := Fin (N + 1)))
    (fun j => ⟨1, hx j⟩) hadj
  exact Proj.isInvertible_twistingSheaf_of_iSup_eq_top
    (MvPolynomial.X (R := ℂ) (σ := Fin (N + 1)))
    (fun j => hx j) hcover 1

end

end
