module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift.fermat
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.orthogonal_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.fermat_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.unitary.dual_vector
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.derivative_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.diffeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.middle_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.middle_hodge
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.middle_hodge_orthogonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.complex_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_square_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry.invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry.middle_action
import Mathlib.RingTheory.RootsOfUnity.Complex

public section

open MvPolynomial TauCeti Projectivization Matrix CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- A diagonal matrix with entries depending on the index times a permutation matrix. -/
theorem diagonal_mul_permMatrix_inv {n : ℕ} (d : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    diagonal d * (σ⁻¹).permMatrix ℂ = (σ⁻¹).permMatrix ℂ * diagonal (d ∘ σ) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases h : σ⁻¹ i = j
  · subst h
    simp [mul_comm]
  · have h' : ¬(Equiv.symm σ) i = j := h
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h']

namespace SmoothCubicEquation

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- The middle cohomology with complex coefficients. -/
local notation "H⁴(" F ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (TopCat.of (Points F)) 4)

/-- The pullback along a diffeomorphism on the middle cohomology with complex coefficients. -/
local notation "pb(" φ ")" =>
  (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom
      (ContinuousMap.mk φ (ContMDiff.continuous (Diffeomorph.contMDiff φ)))) 4))

variable {F : SmoothCubicEquation}

/-- **Classes orthogonal to the derivative classes of the Fermat cubic.** Let `S G` be closed forms
on the Fermat cubic fourfold that are the derivative forms in the directions `G`. A closed real
four-form that is orthogonal to the square of the Kähler form and to the real and imaginary parts of
the forms `S G` for the products `G` of three different variables has a class of type
`(3,1) + (1,3)`. -/
@[blueprint "nl_orthogonal_to_derivative_classes"]
theorem complexClass_mem_of_orthogonal (hF : F.form = ∑ i, X i ^ 3)
    (S : MvPolynomial (Fin (3 + 1 + 2)) ℂ → (HodgeAtoms.closedForms (Fin 4 → ℂ) F.Points).1 4)
    (hS : ∀ G : MvPolynomial (Fin (3 + 1 + 2)) ℂ, G.IsHomogeneous (2 + 1) →
      HasConeValue (S G).1 (fermatDerivativeValue G))
    (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) (hb0 : F.pairing b F.kahlerSquare = 0)
    (hb : ∀ s : Finset (Fin 6), s.card = 3 →
      F.pairing b (complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) (S (∏ i ∈ s, X i))) = 0 ∧
      F.pairing b (complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) (S (∏ i ∈ s, X i))) = 0) :
    F.complexClass b ∈ ((deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1 ⊔
      (deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3 : Submodule ℂ H⁴(F)) := by
  classical
  have := F.finiteDimensional_middleCohomology
  obtain ⟨q, hqn, hqs, hq⟩ := F.exists_complexPairing
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 := ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hζ3 : ζ ^ 3 = 1 := hζ.pow_eq_one
  have hζn : ‖ζ‖ = 1 := hζ.norm'_eq_one (by norm_num)
  have hhom (t : Finset (Fin 6)) (ht : t.card = 3) :
      (∏ i ∈ t, X i : MvPolynomial (Fin (3 + 1 + 2)) ℂ).IsHomogeneous (2 + 1) := by
    have h := IsHomogeneous.prod t (fun i => (X i : MvPolynomial (Fin (3 + 1 + 2)) ℂ)) (fun _ => 1)
      fun i _ => isHomogeneous_X ℂ i
    simpa [ht] using h
  -- the diagonal symmetries
  let d : (Fin 6 → ZMod 3) → Fin 6 → ℂ := fun g i => ζ ^ (g i).val
  have hd3 (g : Fin 6 → ZMod 3) (i : Fin 6) : d g i ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ3, one_pow]
  let U : (Fin 6 → ZMod 3) → unitaryGroup (Fin (5 + 1)) ℂ := fun g =>
    ⟨diagonal (d g), diagonal_mem_unitaryGroup fun i => by rw [norm_pow, hζn, one_pow]⟩
  have hU (g : Fin 6 → ZMod 3) := fermatCubic_diagonal (hd3 g)
  choose φ hφ using fun g => F.exists_unitary_diffeomorph (U g) fun x => by
    rw [hF, ← eval_linearChange, hU]
  -- the permutations
  let V : Equiv.Perm (Fin 6) → unitaryGroup (Fin (5 + 1)) ℂ := fun σ =>
    ⟨(σ⁻¹).permMatrix ℂ, permMatrix_mem_unitaryGroup σ⁻¹⟩
  choose ψ hψ using fun σ => F.exists_unitary_diffeomorph (V σ) fun x => by
    rw [hF, ← eval_linearChange, fermatCubic_permMatrix]
  have hinj : Function.Injective F.toProjective :=
    F.isSmoothEmbedding_real_toProjective.isEmbedding.injective
  -- the action on cohomology
  let T : (Fin 6 → ZMod 3) → H⁴(F) →ₗ[ℂ] H⁴(F) := fun g => pb(φ g)
  let W : Equiv.Perm (Fin 6) → H⁴(F) ≃ₗ[ℂ] H⁴(F) := fun σ =>
    LinearEquiv.ofLinearMap pb(ψ σ) pb((ψ σ).symm)
      (LinearMap.ext fun z => (pullback_comp_apply (ψ σ).symm (ψ σ) (Diffeomorph.refl _ _ _)
        (fun p => ((ψ σ).symm_apply_apply p).symm) z).symm.trans
          (pullback_id_apply _ (fun _ => rfl) z))
      (LinearMap.ext fun z => (pullback_comp_apply (ψ σ) (ψ σ).symm (Diffeomorph.refl _ _ _)
        (fun p => ((ψ σ).apply_symm_apply p).symm) z).symm.trans
          (pullback_id_apply _ (fun _ => rfl) z))
  have hh : F.complexClass F.kahlerSquare ≠ 0 := fun h0 => by
    have h1 := hq F.kahlerSquare F.kahlerSquare
    rw [h0, map_zero] at h1
    exact F.pairing_kahlerSquare_pos.ne (Complex.ofReal_injective (by simpa using h1))
  refine mem_sup_of_orthogonal_characters F.finrank_middleCohomology q hqn hqs ζ hζ T ?_ ?_ W ?_
    (F.complexClass F.kahlerSquare) hh ?_
    (fun s => (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4 (S (∏ i ∈ s.1, X i))) ?_ ?_ _ _
    F.finrank_hodge_three_one F.finrank_hodge_one_three F.disjoint_hodge_three_one_one_three
    ?_ ?_ ?_ ?_ (fun k hk => F.apply_complexClass_kahlerSquare_eq_zero q hq k hk) _ ?_ ?_
  · -- additivity
    refine fun g g' => LinearMap.ext fun z => pullback_comp_apply (φ g') (φ g) (φ (g + g'))
      (fun p => hinj ?_) z
    rw [hφ, hφ, hφ, smul_smul]
    congr 1
    refine Subtype.ext (show diagonal (d (g + g')) = diagonal (d g') * diagonal (d g) from ?_)
    rw [diagonal_mul_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have h := pow_val_sum hζ3 Finset.univ ![g' i, g i]
    simpa [Fin.sum_univ_two, Fin.prod_univ_two, d, add_comm] using h
  · exact fun g u v => pairing_pullback_of_unitary q hq (hφ g) u v
  · -- permutations and diagonal matrices
    refine fun σ g => LinearMap.ext fun z => ?_
    refine (pullback_comp_apply (φ g) (ψ σ) ((ψ σ).trans (φ g)) (fun _ => rfl) z).symm.trans
      (pullback_comp_apply (ψ σ) (φ (g ∘ σ)) ((ψ σ).trans (φ g)) (fun p => hinj ?_) z)
    refine (hφ g _).trans ((congrArg (U g • ·) (hψ σ p)).trans (Eq.trans ?_
      ((hψ σ _).trans (congrArg (V σ • ·) (hφ _ p))).symm))
    simp only [smul_smul]
    congr 1
    exact Subtype.ext (diagonal_mul_permMatrix_inv (d g) σ)
  · intro g
    refine (F.complexClass_mpullback (φ g) (φ g).contMDiff F.kahlerSquare).symm.trans ?_
    rw [mpullback_kahlerSquare_of_unitary (hφ g)]
  · intro s h0
    obtain ⟨η, hη⟩ := exists_mextDeriv_of_class_eq_zero _ h0
    exact derivativeForm_prod_ne_mextDeriv hF (fun G => (S G).1) hS s.2 η hη
  · intro s g
    have h := mpullback_derivativeForm (hS _ (hhom _ s.2)) (hS _ (hhom _ s.2)) (hhom _ s.2)
      (U := U g) (hU g) (prod_X_diagonal (d g) s.1) (hφ g)
    refine (class_mpullback_diffeomorph (φ g) _ (((U g).1.det * ∏ i ∈ s.1, d g i) •
      S (∏ i ∈ s.1, X i)) h).trans ?_
    rw [map_smul]
    congr 1
    have h1 := pow_val_sum hζ3 Finset.univ ![∑ i, g i, ∑ i ∈ s.1, g i]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, cons_val_zero, cons_val_one] at h1
    rw [h1, pow_val_sum hζ3, pow_val_sum hζ3, show (U g).1.det = ∏ i, d g i from det_diagonal]
  · rintro g _ ⟨z, hz, rfl⟩
    exact F.hodge_mpullback (φ g) (φ g).contMDiff (mfderiv_unitary_I_smul (hφ g)) 3 1 z hz
  · rintro g _ ⟨z, hz, rfl⟩
    exact F.hodge_mpullback (φ g) (φ g).contMDiff (mfderiv_unitary_I_smul (hφ g)) 1 3 z hz
  · rintro σ _ ⟨z, hz, rfl⟩
    exact F.hodge_mpullback (ψ σ) (ψ σ).contMDiff (mfderiv_unitary_I_smul (hψ σ)) 3 1 z hz
  · rintro σ _ ⟨z, hz, rfl⟩
    exact F.hodge_mpullback (ψ σ) (ψ σ).contMDiff (mfderiv_unitary_I_smul (hψ σ)) 1 3 z hz
  · rw [hq, hb0, Complex.ofReal_zero]
  · intro s
    rw [class_eq_complexClass_add, map_add, map_smul, hq, hq, (hb s.1 s.2).1, (hb s.1 s.2).2]
    simp

end SmoothCubicEquation

end HodgeAtoms
