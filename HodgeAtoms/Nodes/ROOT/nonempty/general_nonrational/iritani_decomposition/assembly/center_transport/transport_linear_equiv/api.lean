module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.linear_equiv_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open LinearMap (BilinForm)

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

/-- A filtered coefficient substitution transports along a complex linear equivalence of the
coefficient vector space. Pairing and multiplication are conjugated by the induced map on the
tensor product; the curve-class monoid is pulled back along the given multiplicative
equivalence. -/
theorem filteredActualQuantumCoefficientSubstitution_transport_linearEquiv
    {A V V' L M_Y M_Y' : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y] [CommMonoid M_Y']
    (grading : ℤ × ZMod 2 → Submodule ℂ A)
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A)
    [GradedAlgebra 𝒜]
    (𝒱 : ZMod 2 → Submodule ℂ V)
    [DirectSum.Decomposition 𝒱]
    (F : ℕ → Ideal A)
    (ε : V ≃ₗ[ℂ] V')
    (φ : Module.Basis L ℂ V)
    (φ' : Module.Basis L ℂ V')
    (hφ : ∀ i, φ' i = ε (φ i))
    (l₀ : L)
    (deg : L → ℤ)
    (B : BilinForm ℂ V)
    (B' : BilinForm ℂ V')
    (hB : ∀ x y, B' (ε x) (ε y) = B x y)
    (d_dual : L → V)
    (d_dual' : L → V')
    (hd' : ∀ i, d_dual' i = ε (d_dual i))
    (BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A)
    (star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V))
    (e : M_Y ≃* M_Y')
    (pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ)
    (c_Y : M_Y → A)
    (a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ)
    (u : L → A)
    (h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ)
    (v : {l : L // l ≠ l₀ ∧ deg l = 2} → A)
    (u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A)
    (exp_v : M_Y → A)
    (c_eval : L → L → L → A)
    (hsub : filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F φ l₀ deg B d_dual
      BA pair c_Y a u h v u' exp_v c_eval star) :
    letI : DirectSum.Decomposition (fun p : ZMod 2 => (𝒱 p).map ε.toLinearMap) :=
      submoduleDecomposition_map ε 𝒱
    let E := ε.lTensor A
    let inv := E.symm.toLinearMap.toAddMonoidHom
    filteredActualQuantumCoefficientSubstitution grading 𝒜
      (fun p => (𝒱 p).map ε.toLinearMap) F φ' l₀ deg B' d_dual'
      ((BA.comp inv).compl₂ inv)
      (fun l d => pair l (e.symm d)) (fun d => c_Y (e.symm d))
      (fun i j k d I => a i j k (e.symm d) I) u h v u' (fun d => exp_v (e.symm d))
      c_eval
      (((star.comp inv).compl₂ inv).compr₂ E.toLinearMap.toAddMonoidHom) := by
  classical
  let E := ε.lTensor A
  let inv := E.symm.toLinearMap.toAddMonoidHom
  have he : ∀ x α, E (x ⊗ₜ[ℂ] α) = x ⊗ₜ[ℂ] ε α := fun x α => rfl
  have hei : ∀ x v, E.symm (x ⊗ₜ[ℂ] ε v) = x ⊗ₜ[ℂ] v := fun x v => by
    rw [← LinearEquiv.lTensor_tmul (M := A) ε x v]
    exact E.symm_apply_apply _
  have hes : ∀ (x : A) (z : A ⊗[ℂ] V), E (x • z) = x • E z := by
    intro x z
    induction z using TensorProduct.inductionOn with
    | tmul y α => rw [TensorProduct.smul_tmul', LinearEquiv.lTensor_tmul,
        LinearEquiv.lTensor_tmul, TensorProduct.smul_tmul']
    | add y z hy hz => rw [smul_add, map_add, hy, hz, map_add, smul_add]
  have heis : ∀ (x : A) (z : A ⊗[ℂ] V'), E.symm (x • z) = x • E.symm z := by
    intro x z
    apply E.injective
    rw [E.apply_symm_apply, hes, E.apply_symm_apply]
  -- The curve-class equivalence on product index sets.
  let g : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) ≃ M_Y' × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) :=
    Equiv.prodCongr e (Equiv.refl _)
  have hg1 : ∀ p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ), (g p).1 = e p.1 := fun _ => rfl
  have hg2 : ∀ p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ), (g p).2 = p.2 := fun _ => rfl
  rw [filteredActualQuantumCoefficientSubstitution.eq_def] at hsub ⊢
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,hBA,hu,hv,hu',hvnil,hexp,hexpl,
    ⟨ev, hev1, hevm, hevg, hevl, hevI, hsign⟩, hfin, hsum, hs, hb, hd, hun⟩ := hsub
  refine ⟨h1,h2,h3,h4,h5,h6,h7,?h8,?h9,?h10,?h11,?hBA,?hu,?hv,?hu',?hvnil,?hexp,?hexpl,
    ⟨ev, hev1, hevm, hevg, hevl, hevI, hsign⟩, ?hfin, ?hsum, ?hs, ?hb, ?hd, ?hun⟩
  · -- 1. The basis again lands in the corresponding parity piece.
    intro l
    rw [hφ l]
    exact ⟨φ l, h8 l, rfl⟩
  · -- 2. Nondegeneracy of the transported form.
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨x₀, rfl⟩ : ∃ x₀, ε x₀ = x := ⟨ε.symm x, ε.apply_symm_apply x⟩
      have hy : ∀ y₀, B x₀ y₀ = 0 := by
        intro y₀
        rw [← hB]
        exact hx (ε y₀)
      simpa using congrArg ε (h9.1 x₀ hy)
    · intro y hy
      obtain ⟨y₀, rfl⟩ : ∃ y₀, ε y₀ = y := ⟨ε.symm y, ε.apply_symm_apply y⟩
      have hx : ∀ x₀, B x₀ y₀ = 0 := by
        intro x₀
        rw [← hB]
        exact hy (ε x₀)
      simpa using congrArg ε (h9.2 y₀ hx)
  · -- 3. The form still vanishes on mixed parity grades.
    intro i j x y hx hy hij
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.mp hy
    change B' (ε x₀) (ε y₀) = 0
    rw [hB]
    exact h10 i j x₀ y₀ hx₀ hy₀ hij
  · -- 4. The dual basis still evaluates against the basis.
    intro i j
    rw [hd' i, hφ j]
    change B' (ε (d_dual i)) (ε (φ j)) = if j = i then 1 else 0
    rw [hB]
    exact h11 i j
  · -- 5. The transported Koszul-signed extension.
    intro i j k l x y α β hx hy hα hβ
    obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp hα
    obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.mp hβ
    change BA (E.symm (x ⊗ₜ[ℂ] ε a')) (E.symm (y ⊗ₜ[ℂ] ε b')) =
      (-1 : A) ^ (k.val * j.val) * (x * y * algebraMap ℂ A (B' (ε a') (ε b')))
    rw [hei x a', hei y b', hB]
    exact hBA i j k l x y a' b' hx hy ha' hb'
  · -- 6. The grading of the structure constants.
    intro l
    refine ⟨Module.Basis.constr_basis _ _ _ _, (hu l).2⟩
  · -- 7. The divisor coordinates split as constant plus topological nilpotent.
    intro l
    exact hv l
  · -- 8. The non-divisor coordinates are plain.
    intro l
    exact hu' l
  · -- 9. Topological nilpotence of the divisor parts.
    intro l m
    exact hvnil l m
  · -- 10. The exponential values lie in degree zero.
    intro d
    exact hexp (e.symm d)
  · -- 11. The exponential values are limits of the truncated exponential.
    intro d m
    obtain ⟨N, hN⟩ := hexpl (e.symm d) m
    refine ⟨N, fun n hn => ?_⟩
    exact hN n hn
  · -- 12. Finiteness of the support, transported along the curve-class equivalence.
    intro i j k m
    have hfin' := hfin i j k m
    show Set.Finite
      {p : M_Y' × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) |
        (a i j k (e.symm p.1) p.2 *
            Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l (e.symm p.1) * h l)) •
          (c_Y (e.symm p.1) * exp_v (e.symm p.1) *
            ((fun I => (List.map (fun l => u' l ^ I l)
              (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p.2)) ∉ F m}
    have himg :
        {p : M_Y' × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) |
          (a i j k (e.symm p.1) p.2 *
              Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l (e.symm p.1) * h l)) •
            (c_Y (e.symm p.1) * exp_v (e.symm p.1) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p.2)) ∉ F m} =
        g ''
          {p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) |
            (a i j k p.1 p.2 *
                Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
              (c_Y p.1 * exp_v p.1 *
                ((fun I => (List.map (fun l => u' l ^ I l)
                  (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p.2)) ∉ F m} := by
      ext p'
      constructor
      · intro hp'
        refine ⟨(e.symm p'.1, p'.2), hp', Prod.ext (e.apply_symm_apply p'.1) rfl⟩
      · rintro ⟨p, hp, rfl⟩
        show (a i j k (e.symm (g p).1) (g p).2 *
              Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l (e.symm (g p).1) * h l)) •
            (c_Y (e.symm (g p).1) * exp_v (e.symm (g p).1) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) (g p).2)) ∉ F m
        rw [hg1 p, e.symm_apply_apply, hg2 p]
        exact hp
    rw [himg]
    exact Set.Finite.image g hfin'
  · -- 13. Convergence of the coefficient sum, transported likewise.
    intro i j k m S hS
    have hsum' := hsum i j k m
    let S₀ : Finset (M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ)) :=
      S.preimage g g.injective.injOn
    have hcover : ∀ p : M_Y × ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ),
        (a i j k p.1 p.2 *
            Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
          (c_Y p.1 * exp_v p.1 *
            ((fun I => (List.map (fun l => u' l ^ I l)
              (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p.2)) ∉ F m →
        p ∈ S₀ := by
      intro p hp
      apply Finset.mem_preimage.2
      apply hS
      show (a i j k (e.symm (g p).1) (g p).2 *
            Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l (e.symm (g p).1) * h l)) •
          (c_Y (e.symm (g p).1) * exp_v (e.symm (g p).1) *
            ((fun I => (List.map (fun l => u' l ^ I l)
              (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) (g p).2)) ∉ F m
      rw [hg1 p, e.symm_apply_apply, hg2 p]
      exact hp
    have hsumS₀ := hsum' S₀ hcover
    have himage : S = S₀.image g :=
      (Finset.image_preimage_of_bijective S g.bijective).symm
    have hsum_eq :
        ∑ p' ∈ S,
          (a i j k (e.symm p'.1) p'.2 *
              Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l (e.symm p'.1) * h l)) •
            (c_Y (e.symm p'.1) * exp_v (e.symm p'.1) *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p'.2)) =
        ∑ p ∈ S₀,
          (a i j k p.1 p.2 *
              Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
            (c_Y p.1 * exp_v p.1 *
              ((fun I => (List.map (fun l => u' l ^ I l)
                (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p.2)) := by
      rw [himage, Finset.sum_image g.injective.injOn]
      apply Finset.sum_congr rfl
      intro p _
      show (a i j k (e.symm (g p).1) (g p).2 *
            Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l (e.symm (g p).1) * h l)) •
          (c_Y (e.symm (g p).1) * exp_v (e.symm (g p).1) *
            ((fun I => (List.map (fun l => u' l ^ I l)
              (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) (g p).2)) =
        (a i j k p.1 p.2 *
            Complex.exp (∑ l : {l : L // l ≠ l₀ ∧ deg l = 2}, pair l p.1 * h l)) •
          (c_Y p.1 * exp_v p.1 *
            ((fun I => (List.map (fun l => u' l ^ I l)
              (Finset.univ.sort fun x1 x2 => x1 ≤ x2)).prod) p.2))
      rw [hg1 p, e.symm_apply_apply, hg2 p]
    rw [hsum_eq]
    exact hsumS₀
  · -- 14. The transported Koszul sign formula for the product.
    intro i j k l x y α β hx hy hα hβ
    obtain ⟨a', ha', rfl⟩ := Submodule.mem_map.mp hα
    obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.mp hβ
    change E (star (E.symm (x ⊗ₜ[ℂ] ε a')) (E.symm (y ⊗ₜ[ℂ] ε b'))) =
      ((-1 : A) ^ (k.val * j.val) * (x * y)) •
        E (star (E.symm (1 ⊗ₜ[ℂ] ε a')) (E.symm (1 ⊗ₜ[ℂ] ε b')))
    rw [hei x a', hei y b', hei 1 a', hei 1 b', hs i j k l x y a' b' hx hy ha' hb', hes]
  · -- 15. The product is compatible with the extension pairing.
    intro i j k
    rw [hφ i, hφ j, hφ k]
    change BA (E.symm (E (star (E.symm (1 ⊗ₜ[ℂ] ε (φ i))) (E.symm (1 ⊗ₜ[ℂ] ε (φ j))))))
        (E.symm (1 ⊗ₜ[ℂ] ε (φ k))) = c_eval i j k
    rw [hei 1 (φ i), hei 1 (φ j), E.symm_apply_apply, hei 1 (φ k)]
    exact hb i j k
  · -- 16. The product expands in the dual basis.
    intro i j
    rw [hφ i, hφ j]
    show E (star (E.symm (1 ⊗ₜ[ℂ] ε (φ i))) (E.symm (1 ⊗ₜ[ℂ] ε (φ j)))) =
      ∑ k, c_eval i j k • (1 ⊗ₜ[ℂ] d_dual' k)
    rw [hei 1 (φ i), hei 1 (φ j), hd, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd', TensorProduct.smul_tmul', he, TensorProduct.smul_tmul']
  · -- 17. Uniqueness of the transported product.
    intro s hs1 hb1
    let t := ((s.comp E.toLinearMap.toAddMonoidHom).compl₂ E.toLinearMap.toAddMonoidHom).compr₂ inv
    have heq : t = star := by
      apply hun
      · intro i j k l x y α β hx hy hα hβ
        have hεα : ε α ∈ (𝒱 k).map ε.toLinearMap := ⟨α, hα, rfl⟩
        have hεβ : ε β ∈ (𝒱 l).map ε.toLinearMap := ⟨β, hβ, rfl⟩
        change E.symm (s (E (x ⊗ₜ[ℂ] α)) (E (y ⊗ₜ[ℂ] β))) =
          ((-1 : A) ^ (k.val * j.val) * (x * y)) •
            E.symm (s (E (1 ⊗ₜ[ℂ] α)) (E (1 ⊗ₜ[ℂ] β)))
        rw [he, he, he, he, hs1 i j k l x y (ε α) (ε β) hx hy hεα hεβ, heis]
      · intro i j k
        have h' := hb1 i j k
        rw [hφ i, hφ j, hφ k] at h'
        change BA (E.symm (s (1 ⊗ₜ[ℂ] ε (φ i)) (1 ⊗ₜ[ℂ] ε (φ j))))
            (E.symm (1 ⊗ₜ[ℂ] ε (φ k))) = c_eval i j k at h'
        rw [hei 1 (φ k)] at h'
        change BA (E.symm (s (E (1 ⊗ₜ[ℂ] φ i)) (E (1 ⊗ₜ[ℂ] φ j)))) (1 ⊗ₜ[ℂ] φ k) = c_eval i j k
        rw [he, he]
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
