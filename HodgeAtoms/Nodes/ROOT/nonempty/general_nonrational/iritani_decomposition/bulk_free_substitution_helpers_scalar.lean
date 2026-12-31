module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_scalar.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

public section

namespace HodgeAtoms

open scoped TensorProduct

/-- An algebra homomorphism into `X` can be carried along an equality `X = Y` of algebras, together
with an injective homomorphism back. -/
private theorem exists_transported_algHom {X Y : AlgCat.{0} ℂ} (h : X = Y) {K : Type} [CommRing K]
    [Algebra ℂ K] (S₀ : K →ₐ[ℂ] X) :
    ∃ (S : K →ₐ[ℂ] Y) (ψ : Y →ₐ[ℂ] X),
      (∀ s : K → Y, HEq s (fun f => S₀ f) → ∀ f, s f = S f) ∧
      (∀ (t : Y) (f : K), HEq t (S₀ f) → S f = t) ∧
      (∀ f, ψ (S f) = S₀ f) ∧ Function.Injective ψ := by
  subst h
  exact ⟨S₀, AlgHom.id ℂ X, fun s hs f => congrFun (eq_of_heq hs) f,
    fun t f ht => (eq_of_heq ht).symm, fun f => rfl, fun _ _ hxy => hxy⟩

/-- Two algebra homomorphisms on `ℂ[z][a, a⁻¹]` which agree on `z` and on `a` are equal. -/
private theorem laurentPolynomial_algHom_apply_eq {T : Type} [Ring T] [Algebra ℂ T]
    (Φ₁ Φ₂ : LaurentPolynomial (Polynomial ℂ) →ₐ[ℂ] T)
    (hz : Φ₁ (LaurentPolynomial.C Polynomial.X) = Φ₂ (LaurentPolynomial.C Polynomial.X))
    (ha : Φ₁ (LaurentPolynomial.T 1) = Φ₂ (LaurentPolynomial.T 1))
    (q : LaurentPolynomial (Polynomial ℂ)) : Φ₁ q = Φ₂ q := by
  have hTT : ∀ (Φ : LaurentPolynomial (Polynomial ℂ) →ₐ[ℂ] T) (m n : ℤ),
      Φ (LaurentPolynomial.T m) * Φ (LaurentPolynomial.T n) = Φ (LaurentPolynomial.T (m + n)) :=
    fun Φ m n => (map_mul Φ _ _).symm.trans (congrArg Φ (LaurentPolynomial.T_add m n).symm)
  have hT0 : ∀ Φ : LaurentPolynomial (Polynomial ℂ) →ₐ[ℂ] T, Φ (LaurentPolynomial.T 0) = 1 :=
    fun Φ => (congrArg Φ LaurentPolynomial.T_zero).trans (map_one Φ)
  have hinv : Φ₁ (LaurentPolynomial.T (-1)) = Φ₂ (LaurentPolynomial.T (-1)) := by
    refine left_inv_eq_right_inv (a := Φ₁ (LaurentPolynomial.T 1)) ?_ ?_
    · exact (hTT Φ₁ (-1) 1).trans (hT0 Φ₁)
    · rw [ha]
      exact (hTT Φ₂ 1 (-1)).trans (hT0 Φ₂)
  have hC : ∀ p : Polynomial ℂ, Φ₁ (LaurentPolynomial.C p) = Φ₂ (LaurentPolynomial.C p) := by
    intro p
    have h := Polynomial.algHom_ext
      (f := Φ₁.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (LaurentPolynomial (Polynomial ℂ))))
      (g := Φ₂.comp (IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (LaurentPolynomial (Polynomial ℂ)))) hz
    exact DFunLike.congr_fun h p
  have hT : ∀ n : ℤ, Φ₁ (LaurentPolynomial.T n) = Φ₂ (LaurentPolynomial.T n) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact (hT0 Φ₁).trans (hT0 Φ₂).symm
    | succ m ih =>
      exact (hTT Φ₁ _ 1).symm.trans ((congrArg₂ (· * ·) ih ha).trans (hTT Φ₂ _ 1))
    | pred m ih =>
      exact (hTT Φ₁ _ (-1)).symm.trans ((congrArg₂ (· * ·) ih hinv).trans (hTT Φ₂ _ (-1)))
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | C_mul_T n p => rw [map_mul, map_mul, hC p, hT n]

set_option cleanup.letToHave false in
/-- The scalar inclusion of an actual Laurent cone-and-bulk presentation of `T`, as an algebra
homomorphism `S` into `T`, with an injective homomorphism `ψ` back to the completion. The map `S` is
the canonical scalar map read in `T` and takes the Laurent generators to `z` and `a`. -/
theorem exists_transported_laurentScalar {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ} {z a : T} {Q : C → T}
    {b : {k : ℕ // 0 < k} → T} (degA : ℤ)
    (laur : BlowupCoefficientRings.LaurentGradedCompletionData ℂ 2 degA)
    (degC : C →+ ℤ) (wt : C →+ ℝ)
    (data : @BlowupCoefficientRings.ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (h : LaurentConeBulkCoordinatesOn degA laur C degC wt d data
      (AlgCat.of ℂ T) inferInstance z a Q b) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ (S : laur.1 →ₐ[ℂ] T) (ψ : T →ₐ[ℂ] degreewiseBulkCoordinateCompletion data.quotData),
      (∀ s : laur.1 → T, HEq s (laurentConeBulkScalar degA laur C degC wt d data) →
        ∀ f, s f = S f) ∧
      S (laur.presentation.polynomialMap (LaurentPolynomial.C Polynomial.X)) = z ∧
      S (laur.presentation.polynomialMap (LaurentPolynomial.T 1)) = a ∧
      (∀ f, ψ (S f) = degreewiseCompletionCanonicalMap data.quotData
        ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) ∧
      Function.Injective ψ := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨S, ψ, hs, ht, hψ, hinj⟩ := exists_transported_algHom h.1
    ((degreewiseCompletionCanonicalMap data.quotData).comp
      (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft))
  have hG := laurentConeBulkGenerators_z_a degA laur C degC wt d data
  refine ⟨S, ψ, fun s hsc f => hs s (hsc.trans (heq_of_eq (funext fun g =>
    laurentConeBulkScalar_apply degA laur C degC wt d data g))) f,
    ht _ _ (h.2.2.1.trans (heq_of_eq hG.1)), ht _ _ (h.2.2.2.1.trans (heq_of_eq hG.2)),
    hψ, hinj⟩

/-- Two actual presentations of the same coordinates `z` and `a` give every Laurent polynomial the
same value in `T`. -/
theorem laurentScalar_polynomialMap_eq {T : Type} [Ring T] [Algebra ℂ T] {degA₁ degA₂ : ℤ}
    {K₁ K₂ : Type} [CommRing K₁] [Algebra ℂ K₁] [CommRing K₂] [Algebra ℂ K₂]
    {G₁ : ℤ → Submodule ℂ K₁} {G₂ : ℤ → Submodule ℂ K₂}
    (p₁ : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA₁ K₁ G₁)
    (p₂ : BlowupCoefficientRings.LaurentCompletionPresentation ℂ 2 degA₂ K₂ G₂)
    (S₁ : K₁ →ₐ[ℂ] T) (S₂ : K₂ →ₐ[ℂ] T)
    (hz : S₁ (p₁.polynomialMap (LaurentPolynomial.C Polynomial.X)) =
      S₂ (p₂.polynomialMap (LaurentPolynomial.C Polynomial.X)))
    (ha : S₁ (p₁.polynomialMap (LaurentPolynomial.T 1)) =
      S₂ (p₂.polynomialMap (LaurentPolynomial.T 1)))
    (q : LaurentPolynomial (Polynomial ℂ)) :
    S₁ (p₁.polynomialMap q) = S₂ (p₂.polynomialMap q) :=
  laurentPolynomial_algHom_apply_eq (S₁.comp p₁.polynomialMap) (S₂.comp p₂.polynomialMap) hz ha q

end HodgeAtoms
