module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_filtered_sum
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct
open HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open LinearMap (BilinForm)

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- A grading-preserving filtered coefficient automorphism fixing the curve
coefficients transports the evaluation data. Pairing and multiplication are
conjugated by the induced map on the coefficient factor of the tensor product. -/
theorem filteredActualQuantumCoefficientSubstitution_transport
    {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    (grading : ℤ × ZMod 2 → Submodule ℂ A)
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A)
    [GradedAlgebra 𝒜]
    (𝒱 : ZMod 2 → Submodule ℂ V)
    [DirectSum.Decomposition 𝒱]
    (F : ℕ → Ideal A)
    (φ : Module.Basis L ℂ V)
    (l₀ : L)
    (deg : L → ℤ)
    (B : BilinForm ℂ V)
    (d_dual : L → V)
    (BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A)
    (pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ)
    (c_Y : M_Y → A)
    (a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ)
    (u : L → A)
    (h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ)
    (v : {l : L // l ≠ l₀ ∧ deg l = 2} → A)
    (u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A)
    (exp_v : M_Y → A)
    (c_eval : L → L → L → A)
    (star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V))
    (θ : A ≃ₐ[ℂ] A)
    (hg : ∀ w p x, x ∈ grading (w, p) → θ x ∈ grading (w, p))
    (hp : ∀ p x, x ∈ 𝒜 p → θ x ∈ 𝒜 p)
    (hi : ∀ p x, x ∈ 𝒜 p → θ.symm x ∈ 𝒜 p)
    (hf : ∀ n, ∃ m, ∀ x ∈ F m, θ x ∈ F n)
    (hc : ∀ d, θ (c_Y d) = c_Y d)
    (hsub : filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F φ l₀ deg B d_dual
      BA pair c_Y a u h v u' exp_v c_eval star) :
    let E := θ.toLinearEquiv.rTensor V
    let inv := E.symm.toLinearMap.toAddMonoidHom
    filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F φ l₀ deg B d_dual
      (((BA.comp inv).compl₂ inv).compr₂ θ.toLinearMap.toAddMonoidHom)
      pair c_Y a (fun l => θ (u l)) h (fun l => θ (v l)) (fun l => θ (u' l))
      (fun d => θ (exp_v d)) (fun i j k => θ (c_eval i j k))
      (((star.comp inv).compl₂ inv).compr₂ E.toLinearMap.toAddMonoidHom) := by
  classical
  let E := θ.toLinearEquiv.rTensor V
  have he : ∀ x α, E (x ⊗ₜ[ℂ] α) = θ x ⊗ₜ[ℂ] α := fun _ _ => rfl
  have hei : ∀ x α, E.symm (x ⊗ₜ[ℂ] α) = θ.symm x ⊗ₜ[ℂ] α := fun _ _ => rfl
  have hes : ∀ (x : A) (z : A ⊗[ℂ] V), E (x • z) = θ x • E z := by
    intro x z
    induction z using TensorProduct.inductionOn with
    | tmul y α => rw [TensorProduct.smul_tmul', he, he, TensorProduct.smul_tmul',
        smul_eq_mul, smul_eq_mul, map_mul]
    | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
  have heis : ∀ (x : A) (z : A ⊗[ℂ] V), E.symm (x • z) = θ.symm x • E.symm z := by
    intro x z
    apply E.injective
    rw [E.apply_symm_apply, hes, θ.apply_symm_apply, E.apply_symm_apply]
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hsub ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,hBA,hu,hv,hu',hvnil,hexp,hexpl,
    ⟨ev, hev1, hevm, hevg, hevl, hevI, hsign⟩, hfin, hsum, hs, hb, hd, hun⟩ := hsub
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k l x y α β hx hy hα hβ
    change θ (BA (E.symm _) (E.symm _)) = _
    rw [hei, hei, hBA i j k l _ _ _ _ (hi i x hx) (hi j y hy) hα hβ]
    simp only [map_mul, map_pow, map_neg, map_one, θ.apply_symm_apply, θ.commutes]
  · intro l
    exact ⟨Module.Basis.constr_basis _ _ _ _, hg _ _ _ (hu l).2⟩
  · intro l
    exact ⟨by rw [(hv l).1, map_add, θ.commutes], hg _ _ _ (hv l).2⟩
  · intro l
    exact ⟨congrArg θ (hu' l).1, hg _ _ _ (hu' l).2⟩
  · intro l n
    obtain ⟨m, hm⟩ := hf n
    obtain ⟨N, hN⟩ := hvnil l m
    exact ⟨N, fun r hr => by simpa only [map_pow] using hm _ (hN r hr)⟩
  · exact fun d => hg _ _ _ (hexp d)
  · intro d n
    obtain ⟨m, hm⟩ := hf n
    obtain ⟨N, hN⟩ := hexpl d m
    refine ⟨N, fun r hr => ?_⟩
    simpa only [map_sub, map_sum, map_smul, map_pow] using hm _ (hN r hr)
  · refine ⟨θ.toLinearMap.comp ev, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change θ (ev 1) = 1
      rw [hev1, map_one]
    · intro p q
      change θ (ev (p * q)) = θ (ev p) * θ (ev q)
      rw [hevm, map_mul]
    · exact fun j => congrArg θ (hevg j)
    · intro m ℓ
      change θ (ev _) = _
      rw [hevl, map_list_prod, List.map_ofFn]
      rfl
    · intro I hI
      change θ (ev _) = _
      rw [hevI I hI, map_list_prod, List.map_map]
      simp only [Function.comp_def, map_pow]
    · intro m ℓ I hI hℓ
      simpa only [map_list_prod, List.map_ofFn, List.map_map, Function.comp_def, map_pow,
        map_zsmul] using congrArg θ (hsign m ℓ I hI hℓ)
  · intro i j k
    have ht := (map_filteredSum_of_control F F θ.toLinearMap.toAddMonoidHom hf
      _ _ (hfin i j k) (hsum i j k)).1
    simpa only [LinearMap.toAddMonoidHom_coe, AlgEquiv.toLinearMap_apply, map_smul, map_mul,
      hc, map_list_prod, List.map_map, Function.comp_def, map_pow] using ht
  · intro i j k
    have ht := (map_filteredSum_of_control F F θ.toLinearMap.toAddMonoidHom hf
      _ _ (hfin i j k) (hsum i j k)).2
    simpa only [LinearMap.toAddMonoidHom_coe, AlgEquiv.toLinearMap_apply, map_smul, map_mul,
      hc, map_list_prod, List.map_map, Function.comp_def, map_pow] using ht
  · intro i j k l x y α β hx hy hα hβ
    change E (star (E.symm _) (E.symm _)) = _ • E (star (E.symm _) (E.symm _))
    rw [hei, hei, hei, hei, map_one, hs i j k l _ _ _ _ (hi i x hx) (hi j y hy) hα hβ, hes]
    simp only [map_mul, map_pow, map_neg, map_one, θ.apply_symm_apply]
  · intro i j k
    change θ (BA (E.symm (E (star (E.symm _) (E.symm _)))) (E.symm _)) = _
    rw [E.symm_apply_apply, hei, hei, hei, map_one, hb]
  · intro i j
    change E (star (E.symm _) (E.symm _)) = _
    rw [hei, hei, map_one, hd, map_sum]
    simp only [hes, he, map_one]
  · intro s hs' hb'
    let f := E.toLinearMap.toAddMonoidHom
    let t := ((s.comp f).compl₂ f).compr₂ E.symm.toLinearMap.toAddMonoidHom
    have heq : t = star := by
      apply hun
      · intro i j k l x y α β hx hy hα hβ
        change E.symm (s (E _) (E _)) = _ • E.symm (s (E _) (E _))
        rw [he, he, he, he, map_one, hs' i j k l _ _ _ _ (hp i x hx) (hp j y hy) hα hβ, heis]
        simp only [map_mul, map_pow, map_neg, map_one, θ.symm_apply_apply]
      · intro i j k
        apply θ.injective
        change θ (BA (E.symm (s (E _) (E _))) _) = _
        rw [he, he, map_one]
        have h' := hb' i j k
        change θ (BA (E.symm _) (E.symm _)) = _ at h'
        rw [hei, map_one] at h'
        exact h'
    apply AddMonoidHom.ext
    intro x
    apply AddMonoidHom.ext
    intro y
    change s x y = E (star (E.symm x) (E.symm y))
    rw [← heq]
    change s x y = E (E.symm (s (E (E.symm x)) (E (E.symm y))))
    rw [E.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply]

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
