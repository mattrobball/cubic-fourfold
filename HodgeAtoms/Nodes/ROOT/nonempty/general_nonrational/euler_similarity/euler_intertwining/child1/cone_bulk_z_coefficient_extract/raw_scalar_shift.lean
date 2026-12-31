module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The raw scalar tensor map `φ ⊗ id ⊗ id` on the cone-bulk polynomial algebra shifts the
total grading by the degree shift of `φ` and preserves every filtration ideal `J n`. -/
@[blueprint "cone_bulk_raw_scalar_shift"]
theorem coneBulkRaw_scalarShift
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (φ : S →ₗ[R] S) (c : ℤ) (hφ : ∀ (w : ℤ) (s : S), s ∈ GS w → φ s ∈ GS (w + c)) :
    (∀ (w : ℤ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))),
      x ∈ data.grading w →
      TensorProduct.map (TensorProduct.map φ LinearMap.id) LinearMap.id x ∈ data.grading (w + c)) ∧
    (∀ (n : ℕ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))),
      x ∈ data.J n →
      TensorProduct.map (TensorProduct.map φ LinearMap.id) LinearMap.id x ∈ data.J n) := by
  let Ψ : ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) →ₗ[R]
      ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :=
    TensorProduct.map (TensorProduct.map φ LinearMap.id) LinearMap.id
  have hΨgrade : ∀ (w : ℤ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))),
      x ∈ data.grading w → Ψ x ∈ data.grading (w + c) := by
    intro w x hx
    obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
    rw [hgrad_eq] at hx ⊢
    let Gs : TauCeti.InternalGrading R S ℤ := ⟨GS, hS_int⟩
    let Gm : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let Gb : TauCeti.InternalGrading R
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) ℤ :=
      ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
        (superPolyBulkFiltration R d).2.1⟩
    let GSM := TauCeti.InternalGrading.tensorProduct Gs Gm
    have hx2 : x ∈ (GSM.tensorProduct Gb).piece w := hx
    have hSM : ∀ (u : ℤ) (sm : S ⊗[R] AddMonoidAlgebra R M), sm ∈ GSM.piece u →
        TensorProduct.map φ LinearMap.id sm ∈ GSM.piece (u + c) := by
      intro u sm hsm
      refine Gs.tensorProduct_piece_le_of_add_eq Gm
        (C := (GSM.piece (u + c)).comap (TensorProduct.map φ LinearMap.id)) ?_ hsm
      intro p q hpq s hs m hm
      change TensorProduct.map φ LinearMap.id (s ⊗ₜ[R] m) ∈ GSM.piece (u + c)
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      have hmem := TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm
        (hφ p s hs) hm
      rwa [show p + c + q = u + c by omega] at hmem
    refine GSM.tensorProduct_piece_le_of_add_eq Gb
      (C := ((GSM.tensorProduct Gb).piece (w + c)).comap Ψ) ?_ hx2
    intro p q hpq sm hsm b hb
    change Ψ (sm ⊗ₜ[R] b) ∈ (GSM.tensorProduct Gb).piece (w + c)
    have hΨtmul : Ψ (sm ⊗ₜ[R] b) =
        (TensorProduct.map φ LinearMap.id sm) ⊗ₜ[R] b :=
      TensorProduct.map_tmul _ _ _ _
    rw [hΨtmul]
    have hmem := TauCeti.InternalGrading.tmul_mem_tensorProduct GSM Gb (hSM p sm hsm) hb
    rwa [show p + c + q = w + c by omega] at hmem
  have hΨJ : ∀ (n : ℕ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))),
      x ∈ data.J n → Ψ x ∈ data.J n := by
    intro n x hx
    have hJspan := data.J_eq n
    have hx' : x ∈ (data.J n).restrictScalars R := hx
    rw [hJspan] at hx'
    have hgoal : Ψ x ∈ (data.J n).restrictScalars R := by
      rw [hJspan]
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun r _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ r h) hx'
      rintro _ ⟨s, m, b, rfl, hcond⟩
      apply Submodule.subset_span
      refine ⟨φ s, m, b, ?_, hcond⟩
      change TensorProduct.map (TensorProduct.map φ LinearMap.id) LinearMap.id
        ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = (φ s ⊗ₜ[R] m) ⊗ₜ[R] b
      simp [TensorProduct.map_tmul]
    exact hgoal
  exact ⟨hΨgrade, hΨJ⟩

end HodgeAtoms
