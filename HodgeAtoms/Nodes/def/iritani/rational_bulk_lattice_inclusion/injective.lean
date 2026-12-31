module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivial_borel_loop_base_change
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import Mathlib.RingTheory.Flat.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- For a trivial torus action, a polynomial Borel loop is determined by its image with
denominator one in the localized Borel loop cohomology. -/
theorem borelLoopToRational_injective (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) :
    Function.Injective (borelLoopToRational Y) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hp0 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p = 0 :=
    (borelLoopToRational_apply Y p).symm.trans hp
  let D_hom : Submonoid (MvPolynomial Bool ℂ) :=
    Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
  have hD_le : D_hom ≤ nonZeroDivisors (MvPolynomial Bool ℂ) :=
    Submonoid.closure_le.mpr fun s hs => mem_nonZeroDivisors_of_ne_zero hs.1
  have hinj_alg : Function.Injective
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)) :=
    IsLocalization.injective (HomogeneousParameterLocalization ℂ) hD_le
  let fLin : MvPolynomial Bool ℂ →ₗ[ℂ] HomogeneousParameterLocalization ℂ :=
    (Algebra.linearMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)).restrictScalars ℂ
  have hinj_rT : Function.Injective (LinearMap.rTensor (OrdinaryCohomologyRing Y ℂ) fLin) :=
    Module.Flat.rTensor_preserves_injective_linearMap fLin hinj_alg
  let eUnloc := (trivialBorelLoopBaseChange Y htriv).equiv
  let eLoc := trivialActionLocalizedEquiv Y htriv
  have hcomm : ∀ u : MvPolynomial Bool ℂ ⊗[ℂ] OrdinaryCohomologyRing Y ℂ,
      eLoc (LinearMap.rTensor (OrdinaryCohomologyRing Y ℂ) fLin u) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (eUnloc u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul s a =>
      rw [LinearMap.rTensor_tmul]
      have hloc := (trivialActionLocalizedHom_spec Y htriv).2.1 (fLin s ⊗ₜ[ℂ] a)
      rw [hloc, (trivialActionLocalizedHom_spec Y htriv).1]
      have hunloc : eUnloc (s ⊗ₜ[ℂ] a) =
          s • Polynomial.C (ordinaryToBorelCohomology Y htriv a) :=
        (trivialBorelLoopBaseChange Y htriv).equiv_tmul s a
      rw [hunloc, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add u₁ u₂ hu₁ hu₂ =>
      rw [map_add, map_add, map_add, TensorProduct.tmul_add, hu₁, hu₂]
  have h1 : eLoc (LinearMap.rTensor (OrdinaryCohomologyRing Y ℂ) fLin (eUnloc.symm p)) = 0 := by
    rw [hcomm, eUnloc.apply_symm_apply, hp0]
  have h2 : LinearMap.rTensor (OrdinaryCohomologyRing Y ℂ) fLin (eUnloc.symm p) = 0 :=
    eLoc.injective (h1.trans (map_zero _).symm)
  have h3 : eUnloc.symm p = 0 := hinj_rT (h2.trans (map_zero _).symm)
  exact eUnloc.symm.injective (h3.trans (map_zero _).symm)

end HodgeAtoms
