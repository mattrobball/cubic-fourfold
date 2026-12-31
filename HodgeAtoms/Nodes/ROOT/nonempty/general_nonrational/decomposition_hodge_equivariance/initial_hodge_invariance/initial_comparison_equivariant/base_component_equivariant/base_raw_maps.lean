module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.initial_comparison_equivariant.base_component_equivariant.euler_laurent_push

public noncomputable section

namespace HodgeAtoms

/-- The two kinds of raw base series depend linearly on their insertions and
intertwine coefficient changes preserving the normal Chern classes and pushforward. -/
theorem baseRawMaps_equivariant
    {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₗ[ℂ] B) (σ : A ≃ₐ[ℂ] A) (τ : B ≃ₐ[ℂ] B)
    (hf : ∀ a, τ (f a) = f (σ a))
    (r : ℕ) (c : Fin (r + 1) → A) (hc : ∀ i, σ (c i) = c i) :
    let e (ν : ℕ) : Polynomial A :=
      ∑ i : Fin (r + 1), Polynomial.C (c i) *
        ((-(ν : ℂ)) • (Polynomial.X : Polynomial A)) ^ (r - i.val)
    let prod (k : ℕ) := ((List.range (k - 1)).map fun j => e (j + 1)).prod
    let E : PowerSeries (LaurentPolynomial B) := PowerSeries.mk fun k : ℕ =>
      if k = 0 then 1 else
        ∑ m ∈ (prod k).support,
          LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f ((prod k).coeff m)) *
            LaurentPolynomial.T ((m : ℤ) - k)
    let M := PowerSeries.mapAlgHom (AddMonoidAlgebra.mapAlgHom ℤ τ.toAlgHom)
    ∃ (F : B →ₗ[ℂ] PowerSeries (LaurentPolynomial B))
      (G : ℕ → A →ₗ[ℂ] PowerSeries (LaurentPolynomial B)),
      (∀ b, F b = E * PowerSeries.C (LaurentPolynomial.C b)) ∧
      (∀ l a, G l a = PowerSeries.mk fun k : ℕ =>
        if k = 0 then 0 else
          let insertion : Polynomial A := ((-1 : ℂ) ^ l) •
            (Polynomial.C a * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ (l + 1))
          let product := prod k * insertion
          ∑ m ∈ product.support,
            LaurentPolynomial.C ((k.factorial : ℂ)⁻¹ • f (product.coeff m)) *
              LaurentPolynomial.T ((m : ℤ) - k)) ∧
      (∀ b, M (F b) = F (τ b)) ∧ ∀ l a, M (G l a) = G l (σ a) := by
  intro e prod E M
  choose L hL hmap using eulerLaurentPush_linear_equivariant f σ τ hf
  let P := Polynomial.mapAlgHom σ.toAlgHom
  have hC (a : A) : P (Polynomial.C a) = Polynomial.C (σ a) :=
    Polynomial.map_C σ.toAlgHom.toRingHom
  have hX : P Polynomial.X = Polynomial.X := Polynomial.map_X σ.toAlgHom.toRingHom
  have he (ν : ℕ) : P (e ν) = e ν := by
    simp only [e, map_sum, map_mul, hC, hc, map_pow, map_smul, hX]
  have hp (k : ℕ) : P (prod k) = prod k := by
    simp only [prod, map_list_prod, List.map_map, Function.comp_def, he]
  let T := AddMonoidAlgebra.mapAlgHom ℤ τ.toAlgHom
  have hm (p : PowerSeries (LaurentPolynomial B)) (k : ℕ) :
      PowerSeries.coeff k (M p) = T (PowerSeries.coeff k p) :=
    PowerSeries.coeff_map T.toRingHom k p
  have hE : M E = E := by
    apply PowerSeries.ext
    intro k
    rw [hm]
    dsimp only [E]
    rw [PowerSeries.coeff_mk]
    split
    · exact map_one T
    · rw [← hL k (prod k)]
      exact (hmap k (prod k)).trans (congrArg (L k) (hp k))
  let F : B →ₗ[ℂ] PowerSeries (LaurentPolynomial B) :=
    { toFun := fun b => E * PowerSeries.C (LaurentPolynomial.C b)
      map_add' := by intros; rw [map_add, map_add, mul_add]
      map_smul' := by
        intro z b
        rw [RingHom.id_apply, ← mul_smul_comm]
        congr 1
        apply PowerSeries.ext
        intro k
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
        split
        · rw [← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C,
            AddMonoidAlgebra.smul_single]
        · rw [smul_zero] }
  let Q (l k : ℕ) (a : A) := prod k * (((-1 : ℂ) ^ l) •
    (Polynomial.C a * ((k : ℂ) • (Polynomial.X : Polynomial A)) ^ (l + 1)))
  have hQ (l k : ℕ) (a : A) : P (Q l k a) = Q l k (σ a) := by
    simp only [Q, map_mul, hp, map_smul, hC, map_pow, hX]
  let G (l : ℕ) : A →ₗ[ℂ] PowerSeries (LaurentPolynomial B) :=
    { toFun := fun a => PowerSeries.mk fun k => if k = 0 then 0 else L k (Q l k a)
      map_add' := by
        intro a b
        apply PowerSeries.ext
        intro k
        rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        split
        · rw [add_zero]
        · simp only [Q, map_add, add_mul, smul_add, mul_add]
      map_smul' := by
        intro z a
        apply PowerSeries.ext
        intro k
        rw [RingHom.id_apply, PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        split
        · rw [smul_zero]
        · have hz : Polynomial.C (z • a) = z • Polynomial.C a :=
            map_smul (Polynomial.CAlgHom (R := ℂ) (A := A)) z a
          dsimp only [Q]
          rw [hz, smul_mul_assoc, smul_comm _ z, mul_smul_comm, map_smul] }
  refine ⟨F, G, fun _ => rfl, ?_, ?_, ?_⟩
  · intro l a
    apply PowerSeries.ext
    intro k
    change PowerSeries.coeff k (PowerSeries.mk fun i => if i = 0 then 0 else L i (Q l i a)) = _
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, hL]
  · intro b
    change M (E * PowerSeries.C (LaurentPolynomial.C b)) = _
    rw [map_mul, hE]
    have hconst : M (PowerSeries.C (LaurentPolynomial.C b)) =
        PowerSeries.C (LaurentPolynomial.C (τ b)) :=
      (PowerSeries.map_C T.toRingHom _).trans
        (congrArg PowerSeries.C (LaurentPolynomial.mapAlgHom_C τ.toAlgHom b))
    rw [hconst]
    rfl
  · intro l a
    apply PowerSeries.ext
    intro k
    rw [hm]
    simp only [G, LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
    split
    · exact map_zero T
    · exact (hmap k _).trans (congrArg (L k) (hQ l k a))

end HodgeAtoms
