module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.homology_pi_aux

/-!
# Integral classes under `ℚ → ℂ` extension of coefficients

On Tau Ceti singular cohomology `H^k(T; A)` (chains and values in `A`), the change of
coefficients along `ℤ → ℚ` and `ℤ → ℂ` (`singularCoefficientChange`) gives the rational and the
complex reduction of an integral class. The map `j` of extension of coefficients from `ℚ` to `ℂ`
(the change of coefficients along `ℚ → ℂ`, as in `rationalToComplexBettiCoefficients`) carries the rational reduction of an integral class to its
complex reduction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

private lemma coefficientChange_cochain_comp_aux (T : TopCat.{u}) (n : ℕ)
    (f : (T.singularCochainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ))).X n) :
    (((singularCoefficientChange (algebraMap ℚ ℂ) T).1.1.f n).hom
      (((singularCoefficientChange (Int.castRingHom ℚ) T).1.1.f n).hom f) : _) =
      ((singularCoefficientChange (Int.castRingHom ℂ) T).1.1.f n).hom f := by
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : x = x.down • (ULift.up 1 : ULift.{u} ℂ) := by
    apply ULift.ext
    exact (mul_one x.down).symm
  rw [hx, map_smul, map_smul]
  congr 1
  apply ULift.ext
  have h1 := (singularCoefficientChange (algebraMap ℚ ℂ) T).2.1 n
    (((singularCoefficientChange (Int.castRingHom ℚ) T).1.1.f n).hom f) σ
  have h2 := (singularCoefficientChange (Int.castRingHom ℚ) T).2.1 n f σ
  have h3 := (singularCoefficientChange (Int.castRingHom ℂ) T).2.1 n f σ
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2]
  simp

/-- The map `j` of extension of coefficients from `ℚ` to `ℂ` carries the rational reduction of an
integral class to its complex reduction: `j (ρ_ℚ c) = ρ_ℂ c` for every `c ∈ H^k(T; ℤ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.integral_to_complex"]
theorem rationalToComplex_comp_integralToRational (T : TopCat.{u}) (k : ℕ) :
    let ρQ := (singularCoefficientChange (Int.castRingHom ℚ) T).1.2 k
    let ρC := (singularCoefficientChange (Int.castRingHom ℂ) T).1.2 k
    let j := (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 k
    ∀ c : T.singularCohomology (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ)) k,
      j.hom (ρQ.hom c) = ρC.hom c := by
  intro ρQ ρC j c
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyπ
    (T.singularCochainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{u} ℤ))) k)).1 inferInstance c
  obtain ⟨w1, hw1, e1⟩ := coefficientChange_homologyπ_aux (Int.castRingHom ℚ) _ _
    (singularCoefficientChange (Int.castRingHom ℚ) T).1.1 k z
  obtain ⟨w2, hw2, e2⟩ := coefficientChange_homologyπ_aux (algebraMap ℚ ℂ) _ _
    (singularCoefficientChange (algebraMap ℚ ℂ) T).1.1 k w1
  obtain ⟨w3, hw3, e3⟩ := coefficientChange_homologyπ_aux (Int.castRingHom ℂ) _ _
    (singularCoefficientChange (Int.castRingHom ℂ) T).1.1 k z
  have eQ := (congrArg (fun g => g.hom (((T.singularCochainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ))).sc k).homologyπ.hom z)) ((singularCoefficientChange (Int.castRingHom ℚ) T).2.2 k)).trans e1
  have eJ := (congrArg (fun g => g.hom (((T.singularCochainComplex (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ (ModuleCat.of ℚ (ULift.{u} ℚ))).sc k).homologyπ.hom w1)) ((singularCoefficientChange (algebraMap ℚ ℂ) T).2.2 k)).trans e2
  have eC := (congrArg (fun g => g.hom (((T.singularCochainComplex (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{u} ℤ))).sc k).homologyπ.hom z)) ((singularCoefficientChange (Int.castRingHom ℂ) T).2.2 k)).trans e3
  have hw : w2 = w3 := by
    apply (ModuleCat.mono_iff_injective ((T.singularCochainComplex (ModuleCat.of ℂ (ULift.{u} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{u} ℂ))).sc k).iCycles).1 inferInstance
    refine hw2.trans (Eq.trans ?_ hw3.symm)
    rw [hw1]
    exact coefficientChange_cochain_comp_aux T k _
  subst hw
  exact (congrArg _ eQ).trans (eJ.trans eC.symm)

end HodgeAtoms
