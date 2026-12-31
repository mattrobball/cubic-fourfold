module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.actual_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.subst_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.blowup_value_coefficient

public section

namespace HodgeAtoms
open CategoryTheory BlowupCoefficientRings

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," T ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id T T)) _ e

open scoped TensorProduct

/-- Values of a reconstructed solution in a Kirwan basis are equivariant under the bulk substitution of
a matrix `M`, once `M` acts on the Kirwan basis by a matrix with one block for the base and equal
blocks for the copies of the center. -/
theorem isSubstitutionEquivariant_of_reconstructed_values
    (r : ℕ)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    [τ : TopologicalSpace A] {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then -2 else -1)
      (blowupLaurent ℂ (r : ℤ)) C degC wt d data A τ z a Q b)
    (ops : LaurentConeBulkOperators A C d z a Q b)
    {ιX ιZ : ℕ → Type} {m : ℕ}
    [Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))] [LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))]
    [dK : DecidableEq ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)] {D : Type} [AddCommMonoid D]
    (p : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q) → ZMod 2) (e : D →+ ℝ) (curve : D → C)
    {L : ℕ} (j : Fin (L + 1) → {k : ℕ // 0 < k}) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ) (σ : A →ₐ[ℂ] A)
    (hσ : IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b j M))
    {V VX VZ : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {JX JZ : Type*} [Fintype JX] [DecidableEq JX]
    [Fintype JZ] [DecidableEq JZ]
    (c : Module.Basis (Fin (L + 1)) ℂ V) (cX : Module.Basis JX ℂ VX) (cZ : Module.Basis JZ ℂ VZ)
    (v : Module.Basis ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ℂ V)
    (w : (Σ q, ιX q) → VX) (u : (Σ q, ιZ q) → VZ)
    (MX : Matrix JX JX ℂ) (MZ : Matrix JZ JZ ℂ)
    (U : Matrix ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ℂ)
    (UX : Matrix (Σ q, ιX q) (Σ q, ιX q) ℂ) (UZ : Matrix (Σ q, ιZ q) (Σ q, ιZ q) ℂ)
    (hUu : IsUnit U) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (hUX : ∀ a b, U (.inl a) (.inl b) = UX a b)
    (hU0 : ∀ a k, U (.inl a) (.inr k) = 0) (hU1 : ∀ k b, U (.inr k) (.inl b) = 0)
    (hUZ : ∀ q q' l a b, U (.inr ⟨q, l, a⟩) (.inr ⟨q', l, b⟩) = UZ ⟨q, a⟩ ⟨q', b⟩)
    (hU2 : ∀ q q' l l' a b, l ≠ l' → U (.inr ⟨q, l, a⟩) (.inr ⟨q', l', b⟩) = 0)
    (hpar : ∀ i α, v.repr (c α) i ≠ 0 → p i = (d (j α) : ZMod 2))
    (hCM : (Matrix.of fun i α => v.repr (c α) i) * M = U * Matrix.of fun i α => v.repr (c α) i)
    (hBM : (Matrix.of fun i s => cX.repr (w s) i) * UX = MX * Matrix.of fun i s => cX.repr (w s) i)
    (hGM : (Matrix.of fun i s => cZ.repr (u s) i) * UZ = MZ * Matrix.of fun i s => cZ.repr (u s) i)
    (x : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q) → 𝒮(p,e,LaurentSeries ℂ))
    (Ψ : Matrix ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q)) ((Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (t : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q) → A)
    (P : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q) → (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q) → A)
    (τc : JX → A) (ςc : Fin m → JZ → A)
    (Φ : V ⊗[ℂ] A ≃ₗ[ℂ] (VX ⊗[ℂ] A) × (Fin m → VZ ⊗[ℂ] A))
    (hleft : ∀ (f : A) (y : V ⊗[ℂ] A),
      Φ (LinearMap.lTensor V (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor VX (LinearMap.mulLeft ℂ f) (Φ y).1,
          fun j => LinearMap.lTensor VZ (LinearMap.mulLeft ℂ f) ((Φ y).2 j))) :
    let lc := blowupValueCoefficient r C degC wt d data hA
    let β i := ∑ α, v.repr (c α) i • b (j α)
    let scalar (x : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ x)
    let gen i : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X p _ i)
    let lin i := ∑ j, scalar (HahnSeries.C (U i j)) * gen j
    let lift (w : ℂ) : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C w)))
    (∀ i, IsBulkSeriesValue ops lc curve β
      (fun d m k ζ => if ζ = 0 then (((x i).coeff d).coeff m).coeff k else 0) (t i)) →
    (∀ i j, IsBulkSeriesValue ops lc curve β
      (fun d m k ζ => (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val) *
        ((((Ψ i j).coeff d).coeff m).coeff k).coeff ζ) (P i j)) →
    (∀ i, NovikovSuperSubstitution p e lin (x i)
      (∑ j, scalar (HahnSeries.C (U i j)) * x j)) →
    (∀ i j, IsLoopBulkSubstitution p e lin (Ψ i j)
      ((U.map lift * Ψ * (Ring.inverse U).map lift) i j)) →
    (∀ i, τc i = ∑ s, cX.repr (w s) i • t (.inl s)) →
    (∀ l i, ςc l i = ∑ s, cZ.repr (u s) i • t (.inr ⟨s.1, l, s.2⟩)) →
    (∀ i, Φ (v i ⊗ₜ[ℂ] 1) = (∑ s, w s ⊗ₜ[ℂ] P (.inl s) i,
      fun l => ∑ s, u s ⊗ₜ[ℂ] P (.inr ⟨s.1, l, s.2⟩) i)) →
    IsSubstitutionEquivariant c cX cZ σ M MX MZ τc ςc Φ := by
  obtain rfl : dK = fun a b => LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  intro lc β scalar gen lin lift ht hP hx hy hτ hς hcol
  have hlc : lc = _ := blowupValueCoefficient_eq r C degC wt d data hA
  rw [hlc] at ht hP
  obtain ⟨h1, h2⟩ := reconstructed_values_under_substitution r C degC wt d data hA hcoords ops
    p e curve j hj M σ hσ (Matrix.of fun i α => v.repr (c α) i) U hpar hCM hU x Ψ t P ht hP hx hy
  refine isSubstitutionEquivariant_of_reconstructed c cX cZ σ M MX MZ τc ςc Φ hleft
    U hUu UX UZ Sum.inl (fun l s => .inr ⟨s.1, l, s.2⟩) ?_ ?_ v w u
    (Matrix.of fun i α => v.repr (c α) i) ?_ hCM t P h1 h2 hBM hGM hτ hς hcol
  · intro i x
    classical
    rw [show (∑ k, U (.inl i) k • x k) = ∑ k ∈ Finset.univ.image Sum.inl, U (.inl i) k • x k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        rintro (s | s) _ hs
        · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ s)) hs
        · rw [hU0, zero_smul])).symm, Finset.sum_image fun _ _ _ _ h => Sum.inl.inj h]
    simp only [hUX]
  · intro l i x
    classical
    have hinj : Function.Injective (fun s : Σ q, ιZ q =>
        (.inr ⟨s.1, l, s.2⟩ : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))) := by
      rintro ⟨q, s⟩ ⟨q', s'⟩ h
      simp only [Sum.inr.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simpa using h
    rw [show (∑ k, U (.inr ⟨i.1, l, i.2⟩) k • x k) =
      ∑ k ∈ Finset.univ.image (fun s : Σ q, ιZ q =>
        (.inr ⟨s.1, l, s.2⟩ : (Σ q, ιX q) ⊕ (Σ q, Fin m × ιZ q))), U (.inr ⟨i.1, l, i.2⟩) k • x k from
      (Finset.sum_subset (Finset.subset_univ _) (by
        rintro (s | ⟨q, l', s⟩) _ hs
        · rw [hU1, zero_smul]
        · by_cases hl : l = l'
          · subst hl
            exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨q, s⟩ : Σ q, ιZ q))) hs
          · rw [hU2 _ _ _ _ _ _ hl, zero_smul])).symm, Finset.sum_image fun _ _ _ _ h => hinj h]
    exact Finset.sum_congr rfl fun s _ => by rw [hUZ]
  · intro α
    simp only [Matrix.of_apply]
    exact (v.sum_repr (c α)).symm

end HodgeAtoms
