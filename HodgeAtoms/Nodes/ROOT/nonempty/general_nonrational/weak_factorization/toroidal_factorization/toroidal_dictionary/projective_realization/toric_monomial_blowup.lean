module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.monomial_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.coordinate_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.monomial_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.toric_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.toric_map_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.Geometry.Toric.Algebraic.Normal

/-!
# The toric morphism of a projective subdivision is the blow-up of a monomial ideal
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A complex affine space with finitely many coordinates is integral. -/
private theorem isIntegral_affineSpace (n : Type) : IsIntegral (𝔸(n; Spec (CommRingCat.of ℂ))) := by
  let e := AffineSpace.SpecIso n (.of ℂ)
  have h1 : IsIntegral (Spec (.of (MvPolynomial n ℂ))) := inferInstance
  have h2 : Nonempty (𝔸(n; Spec (CommRingCat.of ℂ))) := h1.nonempty.map e.inv
  exact isIntegral_of_isOpenImmersion e.hom

/-- Let `A` be a set of exponents on the rays of a cell `c` such that on every cone `σ` of the
subdivision at `c` one exponent `a₀` is smallest and the differences `a - a₀` generate the integral
linear forms which are nonnegative on `σ`. Then the toric morphism of the subdivision at `c` is the
blow-up of affine space along the monomial ideal of `A`. -/
theorem isBlowUp_toricMap {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] (A : Set (K.rays c → ℕ))
    (hA : ∀ σ ∈ (Δ.fan c).cones, ∃ a₀ ∈ A,
      (∀ a ∈ A, ∀ v ∈ σ, ∑ r, (a₀ r : ℝ) * v r ≤ ∑ r, (a r : ℝ) * v r) ∧
      ∀ u : K.rays c → ℤ, (∀ v ∈ σ, 0 ≤ ∑ r, (u r : ℝ) * v r) →
        u ∈ AddSubmonoid.closure ((fun a r => (a r : ℤ) - a₀ r) '' A)) :
    IsBlowUp (monomialIdealSheaf A) (Δ.toricMap c).left := by
  have h𝔸 := isIntegral_affineSpace (K.rays c)
  have : IsLocallyNoetherian (𝔸(K.rays c; Spec (CommRingCat.of ℂ))) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(K.rays c; Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ))
  let π : (Δ.fan c).algebraicRealization ⟶ 𝔸(K.rays c; Spec (CommRingCat.of ℂ)) :=
    (Δ.toricMap c).left
  have hπ : IsProper π := isProper_toricMap Δ c
  have hne : Nonempty (Δ.fan c).cones := by
    obtain ⟨σ, hσ, -⟩ := (Δ.isSubdivision_affineSpace c).exists_mem_cone
      ((TauCeti.Toric.Fan.mem_affineSpace_cones _ _).2 (.refl _)) (zero_mem _)
    exact ⟨⟨σ, hσ⟩⟩
  have hint := isIntegral_algebraicRealization (Δ.fan c) hne
  choose g hg using fun σ => exists_coordCharacter Δ c σ
  have hg' (σ) (r : K.rays c) (z : K.rays c → ℤ) : (g σ r : (K.rays c → ℤ) →+ ℤ) z = z r := by
    rw [hg σ r]
    exact Pi.basisFun_repr ℤ (K.rays c) z r
  choose a ha hle hgen using fun σ : (Δ.fan c).cones => hA σ.1 σ.2
  have hin (z : K.rays c → ℤ) (r : K.rays c) : K.cellLattice c z r = z r := rfl
  choose e he using fun σ => exists_affineBlowUpAlgebra_monomial (k := ℂ)
    (injective_sum_nsmul_coordinate (Δ.fan c).lattice (hg' σ)) (ha σ)
    (fun a' h' => exists_eq_add_of_forall_le (Δ.fan c).lattice hin (hg' σ) (hle σ a' h'))
    (mem_closure_of_forall_mem_closure (Δ.fan c).lattice hin (hg' σ) (hle σ) (hgen σ))
  let J : Ideal (MvPolynomial (K.rays c) ℂ) := Ideal.span
    ((fun a : K.rays c → ℕ => ∏ r, (MvPolynomial.X r : MvPolynomial (K.rays c) ℂ) ^ a r) '' A)
  let y (σ : (Δ.fan c).cones) : J := ⟨_, Ideal.subset_span ⟨a σ, ha σ, rfl⟩⟩
  let E (σ : (Δ.fan c).cones) := (e σ).symm.toCommRingCatIso
  have hE (σ) : IsIso (Spec.map (E σ).hom) := inferInstance
  refine isBlowUp_of_charts (monomialIdealSheaf A) π
    (S := (Δ.fan c).cones) (R := fun _ => MvPolynomial (K.rays c) ℂ)
    (fun _ => (AffineSpace.SpecIso (K.rays c) (.of ℂ)).inv) (fun _ => J)
    (fun _ => comap_SpecIso_inv_monomialIdealSheaf A) y
    (fun σ => Spec.map (E σ).hom ≫ (Δ.fan c).affineToricChartι σ) (fun σ => ?_) fun x => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (Spec.map (E σ).hom ≫ ·)
      (affineToricChartι_comp_toricMap Δ c σ (hg σ))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Spec.map_comp _ _).symm).trans ?_)
    refine congrArg (fun k => Spec.map k ≫ _) (CommRingCat.hom_ext (RingHom.ext fun p => ?_))
    exact (e σ).symm_apply_eq.2 (he σ p).symm
  · obtain ⟨σ, z, rfl⟩ := (Δ.fan c).exists_affineToricChartι_apply_eq x
    obtain ⟨w, rfl⟩ := (Spec.map (E σ).hom).surjective z
    exact ⟨σ, w, Scheme.Hom.comp_apply _ _ _⟩

end HodgeAtoms
