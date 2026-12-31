module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Finite
public import TauCeti.LinearAlgebra.Basis.SumExtend

@[expose] public section

noncomputable section

open MvPolynomial

namespace HodgeAtoms

/-- Four linearly independent linear forms in six variables over a field extend to a linear
coordinate system: some graded automorphism of the polynomial ring sends the `i`-th form to the
coordinate `x_{i+2}`, hence sends the ideal of the forms to `(x₂, x₃, x₄, x₅)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.coordinate_change"]
theorem lineDegreeCoordinateChange {K : Type*} [Field K]
    (ℓ : Fin 4 → MvPolynomial (Fin 6) K)
    (hℓ : ∀ i, ℓ i ∈ homogeneousSubmodule (Fin 6) K 1)
    (hind : LinearIndependent K ℓ) :
    ∃ e : MvPolynomial (Fin 6) K ≃ₐ[K] MvPolynomial (Fin 6) K,
      (∀ i, e (X i) ∈ homogeneousSubmodule (Fin 6) K 1) ∧
      Submodule.span K (Set.range fun i : Fin 6 => e (X i)) =
        homogeneousSubmodule (Fin 6) K 1 ∧
      Ideal.map (e : MvPolynomial (Fin 6) K →+* MvPolynomial (Fin 6) K)
          (Ideal.span (Set.range ℓ)) =
        Ideal.span {X (2 : Fin 6), X (3 : Fin 6), X (4 : Fin 6), X (5 : Fin 6)} ∧
      ∀ i : Fin 4, e (ℓ i) = X (Fin.natAdd 2 i) := by
  classical
  let V := homogeneousSubmodule (Fin 6) K 1
  have hXmem : ∀ j : Fin 6, (X j : MvPolynomial (Fin 6) K) ∈ V := fun j => by
    rw [show V = Submodule.span K (Set.range X) from homogeneousSubmodule_one_eq_span_X]
    exact Submodule.subset_span ⟨j, rfl⟩
  let XV : Fin 6 → V := fun j => ⟨X j, hXmem j⟩
  have hXli : LinearIndependent K XV :=
    LinearIndependent.of_comp V.subtype (by
      simpa [Function.comp_def, XV] using (MvPolynomial.linearIndependent_X (Fin 6) K))
  have hXspan : ⊤ ≤ Submodule.span K (Set.range XV) := by
    rintro ⟨v, hv⟩ -
    have hv' : v ∈ Submodule.span K (Set.range (X : Fin 6 → MvPolynomial (Fin 6) K)) := by
      rwa [← homogeneousSubmodule_one_eq_span_X]
    have hmap : Submodule.map V.subtype (Submodule.span K (Set.range XV)) =
        Submodule.span K (Set.range (X : Fin 6 → MvPolynomial (Fin 6) K)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← hmap] at hv'
    obtain ⟨w, hw, hwv⟩ := hv'
    have : w = ⟨v, hv⟩ := Subtype.ext hwv
    exact this ▸ hw
  let bX : Module.Basis (Fin 6) K V := Module.Basis.mk hXli hXspan
  let ℓV : Fin 4 → V := fun i => ⟨ℓ i, hℓ i⟩
  have hℓV : LinearIndependent K ℓV :=
    LinearIndependent.of_comp V.subtype (by simpa [Function.comp_def, ℓV] using hind)
  let b := Module.Basis.sumExtend hℓV
  have : Module.Finite K V := Module.Finite.of_basis bX
  have : Finite (Fin 4 ⊕ Module.Basis.sumExtendIndex hℓV) := Module.Finite.finite_basis b
  have : Finite (Module.Basis.sumExtendIndex hℓV) :=
    Finite.of_injective (Sum.inr : _ → Fin 4 ⊕ _) Sum.inr_injective
  haveI : Fintype (Module.Basis.sumExtendIndex hℓV) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.sumExtendIndex hℓV) = 2 := by
    have h1 := Module.finrank_eq_card_basis bX
    have h2 := Module.finrank_eq_card_basis b
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
    omega
  let τ : Module.Basis.sumExtendIndex hℓV ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let σ : Fin 4 ⊕ Module.Basis.sumExtendIndex hℓV ≃ Fin 6 :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr τ (Equiv.refl _)).trans finSumFinEquiv)
  let b' : Module.Basis (Fin 6) K V := b.reindex σ
  have hb' : ∀ i : Fin 4, b' (Fin.natAdd 2 i) = ℓV i := by
    intro i
    have : σ (Sum.inl i) = Fin.natAdd 2 i := by
      change finSumFinEquiv (Sum.inr i) = _
      exact finSumFinEquiv_apply_right i
    rw [← this]
    simp [b', b, Module.Basis.sumExtend_apply_inl]
  let E : V ≃ₗ[K] V := b'.equiv bX (Equiv.refl _)
  have hE : ∀ j, E (b' j) = XV j := by
    intro j
    simp [E, bX, Module.Basis.mk_apply]
  let ψ : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
    aeval fun j => (E (XV j) : MvPolynomial (Fin 6) K)
  let φ : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
    aeval fun j => (b' j : MvPolynomial (Fin 6) K)
  have hψV : ∀ v : V, ψ v = E v := by
    intro v
    have : ψ.toLinearMap ∘ₗ V.subtype = V.subtype ∘ₗ E.toLinearMap := by
      refine bX.ext fun j => ?_
      simp [bX, Module.Basis.mk_apply, ψ, XV]
    exact congrArg (fun f => f v) this
  have hφV : ∀ v : V, φ (E v) = v := by
    intro v
    have : φ.toLinearMap ∘ₗ V.subtype ∘ₗ E.toLinearMap = V.subtype := by
      refine b'.ext fun j => ?_
      simp [hE, φ, XV]
    exact congrArg (fun f => f v) this
  have hψφ : ψ.comp φ = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [φ, hψV, hE, XV]
  have hφψ : φ.comp ψ = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simpa [ψ, XV] using hφV (XV j)
  let e : MvPolynomial (Fin 6) K ≃ₐ[K] MvPolynomial (Fin 6) K :=
    AlgEquiv.ofAlgHom ψ φ hψφ hφψ
  have heX : ∀ j, e (X j) = (E (XV j) : MvPolynomial (Fin 6) K) := by
    intro j
    simp [e, ψ]
  have heℓ : ∀ i : Fin 4, e (ℓ i) = X (Fin.natAdd 2 i) := by
    intro i
    have h := hψV (ℓV i)
    rw [← hb' i, hE] at h
    simpa [e, hb', XV, ℓV] using h
  refine ⟨e, fun j => by rw [heX]; exact (E (XV j)).2, ?_, ?_, heℓ⟩
  · have hspan : Submodule.span K (Set.range fun j => E (XV j)) = ⊤ := by
      have hfun : (⇑(bX.map E)) = fun j => E (XV j) := by
        funext j
        simp [bX, Module.Basis.map_apply, Module.Basis.mk_apply]
      rw [← hfun]
      exact (bX.map E).span_eq
    have := congrArg (Submodule.map V.subtype) hspan
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
    simpa [Function.comp_def, heX] using this
  · rw [Ideal.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      have := heℓ i
      simp only [RingHom.coe_coe] at *
      rw [this]
      fin_cases i <;> simp <;> decide
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨ℓ 0, ⟨0, rfl⟩, heℓ 0⟩
      · exact ⟨ℓ 1, ⟨1, rfl⟩, heℓ 1⟩
      · exact ⟨ℓ 2, ⟨2, rfl⟩, heℓ 2⟩
      · exact ⟨ℓ 3, ⟨3, rfl⟩, heℓ 3⟩

end HodgeAtoms
