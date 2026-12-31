module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient

public section

open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- A map of the curve monoid algebra that multiplies each coefficient by a scalar preserves
the total grading and the filtration ideals of the cone-bulk polynomial algebra. -/
theorem coneBulkRaw_curveShift
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (χ : M → R) (Dm : AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M)
    (hDm : ∀ (m : AddMonoidAlgebra R M) (q : M), (Dm m).coeff q = χ q * m.coeff q) :
    (∀ (w : ℤ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))),
      x ∈ data.grading w →
      TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id x ∈ data.grading w) ∧
    (∀ (n : ℕ) (x : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))),
      x ∈ data.J n →
      TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id x ∈ data.J n) := by
  have hsupp : ∀ (m : AddMonoidAlgebra R M) (q : M), q ∈ (Dm m).coeff.support →
      q ∈ m.coeff.support := by
    intro m q hq
    rw [Finsupp.mem_support_iff] at hq ⊢
    intro h0
    exact hq (by rw [hDm, h0, mul_zero])
  refine ⟨?_, ?_⟩
  · intro w x hx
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
    have hDm_grade : ∀ (u : ℤ) (m : AddMonoidAlgebra R M),
        m ∈ AddMonoidAlgebra.gradeBy R degM u →
        Dm m ∈ AddMonoidAlgebra.gradeBy R degM u := by
      intro u m hm
      rw [AddMonoidAlgebra.mem_gradeBy_iff] at hm ⊢
      intro q hq
      exact hm (hsupp m q hq)
    have hSM : ∀ (u : ℤ) (sm : S ⊗[R] AddMonoidAlgebra R M), sm ∈ GSM.piece u →
        TensorProduct.map LinearMap.id Dm sm ∈ GSM.piece u := by
      intro u sm hsm
      refine Gs.tensorProduct_piece_le_of_add_eq Gm
        (C := (GSM.piece u).comap (TensorProduct.map LinearMap.id Dm)) ?_ hsm
      intro p q hpq s hs m hm
      change TensorProduct.map LinearMap.id Dm (s ⊗ₜ[R] m) ∈ GSM.piece u
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
      have hmem := TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm hs (hDm_grade q m hm)
      rwa [show p + q = u by omega] at hmem
    refine GSM.tensorProduct_piece_le_of_add_eq Gb
      (C := ((GSM.tensorProduct Gb).piece w).comap
        (TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id)) ?_ hx2
    intro p q hpq sm hsm b hb
    change TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id
        (sm ⊗ₜ[R] b) ∈ (GSM.tensorProduct Gb).piece w
    rw [TensorProduct.map_tmul, LinearMap.id_apply]
    have hmem := TauCeti.InternalGrading.tmul_mem_tensorProduct GSM Gb (hSM p sm hsm) hb
    rwa [show p + q = w by omega] at hmem
  · intro n x hx
    have hJspan := data.J_eq n
    have hx' : x ∈ (data.J n).restrictScalars R := hx
    rw [hJspan] at hx'
    have hgoal : TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id x ∈
        (data.J n).restrictScalars R := by
      rw [hJspan]
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun r _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ r h) hx'
      rintro _ ⟨s, m, b, rfl, hcond⟩
      apply Submodule.subset_span
      refine ⟨s, Dm m, b, ?_, ?_⟩
      · change TensorProduct.map (TensorProduct.map LinearMap.id Dm) LinearMap.id
          ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = (s ⊗ₜ[R] Dm m) ⊗ₜ[R] b
        simp [TensorProduct.map_tmul]
      · rcases hcond with hm | hb
        · left
          exact AddMonoidAlgebra.mem_supported.mpr fun q hq =>
            AddMonoidAlgebra.mem_supported.mp hm (hsupp m q hq)
        · exact Or.inr hb
    exact hgoal

end HodgeAtoms
