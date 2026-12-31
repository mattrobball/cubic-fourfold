module

public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree.api
import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.basis_degree

public section

namespace HodgeAtoms

/-- A power of the equivariant parameter times a homogeneous class is homogeneous. -/
theorem borelLambda_pow_mul_component (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (x : BorelCohomologyRing Y ℂ) (n : ℕ) (hx : ∀ k, k ≠ n → x k = 0) (j : ℕ) :
    ∃ a : borelCohomology (ModuleCat.of ℂ ℂ) Y (n + 2 * j), (borelLambda Y ℂ) ^ j * x =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) _ a := by
  induction j with
  | zero =>
    refine ⟨x n, ?_⟩
    rw [pow_zero, one_mul]
    change x = DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) n (x n)
    ext k : 1
    by_cases hk : k = n
    · subst hk
      exact (DirectSum.of_eq_same
        (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) k (x k)).symm
    · rw [hx k hk]
      exact (DirectSum.of_eq_of_ne
        (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) n k (x n) hk).symm
  | succ j ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨a2, hlam⟩ := borelLambda_degree_two Y ℂ
    rw [pow_succ', mul_assoc, ha, hlam, DirectSum.of_mul_of,
      show n + 2 * (j + 1) = 2 + (n + 2 * j) by omega]
    exact ⟨_, rfl⟩

/-- The projection of the cohomology ring to one degree. -/
private noncomputable def borelDegreeProjection (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (e : ℕ) : BorelCohomologyRing Y ℂ →+ BorelCohomologyRing Y ℂ :=
  (DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) e).comp
    (DFinsupp.evalAddMonoidHom e)

/-- The projection to one degree is the inclusion of that component. -/
private theorem borelDegreeProjection_apply (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (e : ℕ) (x : BorelCohomologyRing Y ℂ) : borelDegreeProjection Y e x =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) e (x e) :=
  rfl

/-- A homogeneous loop polynomial has homogeneous coordinates in a homogeneous basis of
equivariant cohomology over the polynomial ring in the equivariant parameter. -/
theorem exists_loop_coordinates_of_mem_piece (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] {I : Type*} [Finite I] :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ) := Module.compHom (BorelCohomologyRing Y ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    ∀ (b : Module.Basis I (Polynomial ℂ) (BorelCohomologyRing Y ℂ)) (degree : I → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : BorelLoopCohomologyRing Y ℂ) (n : ℤ), P ∈ (borelLoopIntegerGrading Y).piece n →
        ∃ c : (I × ℕ) →₀ Polynomial ℂ,
          (c.sum fun t a => Polynomial.C (a • b t.1) * Polynomial.X ^ t.2) = P ∧
          ∀ i z k, (c (i, z)).coeff k ≠ 0 →
            (degree i : ℤ) + 2 * (z : ℤ) + 2 * (k : ℤ) = n := by
  letI : Module (Polynomial ℂ) (BorelCohomologyRing Y ℂ) := Module.compHom (BorelCohomologyRing Y ℂ)
    (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  refine fun b degree hb P n hP => ?_
  rw [borelLoopIntegerGrading_piece, mem_borelLoopIntegerDegree_iff] at hP
  obtain ⟨c, hc, hsum⟩ := exists_loop_coordinates b P
  refine ⟨c, hsum, fun i z k hk => ?_⟩
  rw [hc] at hk
  have hπ : ∀ (e : ℕ) (i : I) (j : ℕ) (a : ℂ),
      borelDegreeProjection Y e (Polynomial.monomial j a • b i) =
        if degree i + 2 * j = e then Polynomial.monomial j a • b i else 0 := by
    intro e i j a
    obtain ⟨x, hx⟩ := borelLambda_pow_mul_component Y (b i) (degree i) (hb i) j
    have hmon : Polynomial.monomial j a • b i = a •
        DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) _ x := by
      rw [← hx]
      change Polynomial.aeval (borelLambda Y ℂ) (Polynomial.monomial j a) * b i = _
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mul_assoc]
    rw [hmon, borelDegreeProjection_apply, DirectSum.smul_apply]
    by_cases he : degree i + 2 * j = e
    · subst he
      rw [ite_eq_left rfl, DirectSum.of_eq_same]
      exact DirectSum.of_smul (M := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) ℂ
        (degree i + 2 * j) a x
    · rw [ite_eq_right he, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he), smul_zero, map_zero]
  by_cases hz : ∃ e : ℕ, (e : ℤ) + 2 * (z : ℤ) = n
  · obtain ⟨e, he⟩ := hz
    have hx : borelDegreeProjection Y e (P.coeff z) = P.coeff z := by
      rw [borelDegreeProjection_apply]
      ext k : 1
      by_cases hk : k = e
      · subst hk
        exact DirectSum.of_eq_same
          (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) k (P.coeff z k)
      · rw [hP z k fun h => hk (by omega)]
        exact DirectSum.of_eq_of_ne
          (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) e k (P.coeff z e) hk
    have h := basis_repr_coeff_degree_eq b degree e (borelDegreeProjection Y e) (hπ e) _ hx i k hk
    omega
  · have h0 : P.coeff z = 0 := by
      ext k : 1
      exact hP z k fun h => hz ⟨k, h⟩
    rw [h0, map_zero, Finsupp.zero_apply, Polynomial.coeff_zero] at hk
    exact absurd rfl hk

end HodgeAtoms
