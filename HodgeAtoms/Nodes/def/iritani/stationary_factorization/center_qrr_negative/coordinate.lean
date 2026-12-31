module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_flow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.output_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_stage_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.polyVar.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.convolution
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.finite
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.evaluation
import Mathlib.Tactic

public section
open scoped Classical TensorProduct
namespace HodgeAtoms.QRR

/-- At a fixed monomial, negative stage J coordinates stabilize to the
descendant coefficient of the output correlator. -/
theorem jStage_neg_coordinate {Γ J H I : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype J] [Ring H] [Algebra ℂ H] [Fintype I] [DecidableEq I]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    (hΓ : ∀ d, Even (degΓ d))
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (hfin : ∀ n : ℕ, {d | ω d < ((n+1 : ℕ) : ℝ)}.Finite)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dual : I → H) (M : ℕ) (c : ℕ → H)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (hcp : ∀ m d (v : Fin m → I) k, Odd (∑ i, deg (v i)) → corr m d (fun i => φ (v i)) k = 0)
    (hc2 : ∀ m a k, m ≤ 2 → corr m 0 a k = 0)
    (hbound : ∀ m d, ∃ B, ∀ a k, B < ∑ i, k i → corr m d a k = 0)
    (hsymm : ∀ m d (v : Fin m → I) k (σ : Equiv.Perm (Fin m)),
      corr m d (fun i => φ (v (σ i))) (k ∘ σ) =
        bulkKoszulSign (fun i => (deg (v i) : ℤ)) σ • corr m d (fun i => φ (v i)) k)
    (hP : ∀ n, IsSuperParity (stageParity degΓ ω w pos n))
    (pow : J → ℕ) (cls : J → I) (hp : ∀ j, ((deg (cls j) : ℤ) : ZMod 2) = w j)
    (hx0 : ∀ j, polyVar Γ w j ∈ filtration ω w pos 0)
    (q : ℕ) (b : I) (L : ℕ) (d : Γ) (m : J →₀ ℕ)
    (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) :
    let γ := fun i e => ∑ j ∈ Finset.range (M+1), Polynomial.monomial j (φ.repr (c j * dual e) i)
    let C := fun r e (v : Fin r → I) k => corr r e (fun i => φ (v i)) k
    ∃ N : ℕ, ∀ n ≥ N,
      let π := Ideal.Quotient.mkₐ ℂ (filtration ω w pos n)
      let t : LoopStage ω w pos H n :=
        ∑ j, HahnSeries.single (pow j : ℤ) (π (polyVar Γ w j)) ⊗ₜ[ℂ] φ (cls j)
      ∀ f : Poly Γ w, π f = loopCoord ω w pos φ n (-(q : ℤ) - 1) b
        (jStage degΓ ω w pos corr φ deg dual M c n t) →
      (polyBasis Γ w).repr f ((L,d),(a,s)) =
        descendantBulkCoefficient (fun j => decide (Odd (w j))) m fun l =>
          (((∏ i, (-1 : ℤ) ^ pow (l.get i)) •
            outputCorrelator deg γ C l.length d (cls ∘ l.get) (pow ∘ l.get) (q,b))).coeff L := by
  intro γ C
  let E := fun (e : Γ) (r : ℕ) (v : Fin r → J) =>
    (∏ i, (-1 : ℤ) ^ pow (v i)) • outputCorrelator deg γ C r e (cls ∘ v) (pow ∘ v) (q,b)
  let F := fun e (l : List J) => E e l.length l.get
  have ofFn (e : Γ) (r : ℕ) (v : Fin r → J) : F e (List.ofFn v) = E e r v := by
    have transport (k : ℕ) (u : Fin k → J) (hk : k = r)
        (hu : ∀ i, u i = v (Fin.cast hk i)) : E e k u = E e r v := by
      subst k
      rw [funext hu]
      rfl
    exact transport _ _ List.length_ofFn (List.get_ofFn v)
  have symm (e : Γ) (r : ℕ) (v : Fin r → J) (σ : Equiv.Perm (Fin r)) :
      F e (List.ofFn (v ∘ σ)) = (bulkKoszulSign (w ∘ v) σ : ℂ) • F e (List.ofFn v) := by
    rw [ofFn, ofFn, Int.cast_smul_eq_zsmul]
    have hsign : bulkKoszulSign (fun i => (deg ((cls ∘ v) i) : ℤ)) σ =
        bulkKoszulSign (w ∘ v) σ :=
      bulkKoszulSign_congr_odd (fun i => odd_iff_of_cast_eq (hp (v i))) σ
    dsimp only [E]
    rw [← Function.comp_assoc cls v σ, ← Function.comp_assoc pow v σ,
      outputCorrelator_symm deg γ C hsymm, hsign,
      show (∏ i, (-1 : ℤ) ^ pow ((v ∘ σ) i)) = ∏ i, (-1 : ℤ) ^ pow (v i) from
        Equiv.prod_comp σ (fun i => (-1 : ℤ) ^ pow (v i)), smul_comm]
  obtain ⟨N,hN⟩ := wordSeries_aeval_coordinate ω w pos hω hω0 L d m a s ha hs
  refine ⟨max N m.degree, ?_⟩
  intro n hn π t f hf
  let D := insert d (hfin n).toFinset
  have hD : ∀ e, e ∉ D → Ideal.Quotient.mk (filtration ω w pos n) (polyMonomial Γ w 0 e) = 0 := by
    intro e he
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply polyMonomial_mem_filtration_of_energy_le ω w pos n
    exact le_of_not_gt fun h => he (Finset.mem_insert_of_mem ((hfin n).mem_toFinset.mpr h))
  have hv (j : J) : π (polyVar Γ w j) ∈ stageParity degΓ ω w pos n (w j) := by
    refine mem_stageParity degΓ ω w pos (w := w j) rfl ?_
    rw [TauCeti.GradedAlgebra.quotientPiece_def]
    exact ⟨_,polyVar_mem w degΓ j,rfl⟩
  have hv0 (j : J) : π (polyVar Γ w j) ∈ stageSmall ω w pos n :=
    (mem_stageSmall_iff ω w pos n _).mpr ⟨_,hx0 j,rfl⟩
  refine hN n (max_le_iff.mp hn).1 _ (hP n) hv D (3*(n+1)) F (Finset.mem_insert_self ..)
    (by have := (max_le_iff.mp hn).2; omega) (fun e _ => symm e) f ?_
  refine hf.trans ((loopCoord_jStage_neg_finite degΓ ω w pos hΓ hω hω0 φ deg dual M c corr
    hcp hc2 hbound n (hP n) D hD pow cls hp _ hv hv0 q b).trans ?_)
  refine congrArg (fun A => wordSeries w (3*(n+1)) A (fun j => π (polyVar Γ w j))) ?_
  funext r v
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ofFn]
  dsimp only [E]
  rw [outputCorrelator_def]
  rfl

end HodgeAtoms.QRR
