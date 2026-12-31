module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_index.api
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.loop_coordinates
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.solution_character
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
import Mathlib.Tactic
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- Simultaneously realize the ordinary J coordinates on a finite alphabet,
setting negative inverse degrees and repeated odd labels to zero. -/
theorem lineQrrOrdinary_coordinates
    {r : ℕ} [NeZero r] (φ : Module.Basis (Fin r) ℂ HC) (degree : Fin r → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (degree i))
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜)
    (U : Finset (Fin r ×ₗ (ℕ ×ₗ ℤ)))
    (u : (qrrAdmissibleCompletion Y 𝒜 h𝒜 (bulkPos (U := U)) bulkPos_strictMono
      (bulkWeightOfFinset degree U)).admissibleInputs) :
    let D := effectiveNumericalCurveClasses Y.over.hom
    let B := Fin r ×ₗ (ℕ ×ₗ ℤ)
    let ω := energyOnEffectiveNumericalClasses Y.over.hom 𝒜
    let w := bulkWeightOfFinset degree U
    let pos := bulkPos (U := U)
    let ord := qrrNormalizedTwist Y 𝒜 h𝒜 pos bulkPos_strictMono w ∅ (Finset.notMem_empty 0)
      (fun α => False.elim (Finset.notMem_empty α.1 α.2))
    let P := ord.jFunction φ degree hφ u
    ∃ y : D × ℤ → (↥U →₀ ℕ) → LaurentPolynomial HC,
      (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) → y x m = 0) ∧
      ∀ (d : D) (L : ℕ) (m : ↥U →₀ ℕ)
        (e : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)}),
        (∀ u h, e ⟨u,h⟩ = m u) →
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) →
        ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℤ) (b : Fin r) (v : Poly D w),
          Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n k b (P.1 n) →
          (polyBasis D w).repr v ((L,d),(e,s)) = φ.repr ((y (d,L) m).coeff (k-1)) b := by
  intro D B ω w pos ord P
  choose z hz using loopLaurentCoordinates Y 𝒜 h𝒜 pos bulkPos_strictMono w φ degree hφ u
  choose e s hes using lineBulkIndex degree U
  let bad (m : ↥U →₀ ℕ) := ∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b
  refine ⟨fun x m => if x.2 < 0 ∨ bad m then 0 else z ((x.2.toNat,x.1),(e m,s m)),
    fun x m h => if_pos h,?_⟩
  intro d L m a t ha ht
  obtain ⟨hn,rfl,rfl⟩ := (hes m).2 a t ha ht
  have hh : ¬ ((L : ℤ) < 0 ∨ bad m) := not_or.mpr ⟨Int.not_lt.mpr (Int.natCast_nonneg _),hn⟩
  simp only [ite_eq_right hh,Int.toNat_natCast]
  exact hz ((L,d),(e m,s m))

/-- Extract homogeneous normalized ordinary factors on the finite bulk alphabet
and read off their signed Laurent coordinates in the QRR completion. -/
theorem lineQrrOrdinary_solution
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    (a : ℤ) (ha : a = -1 ∨ a = 1)
    (rd : effectiveNumericalCurveClasses Y.over.hom →+ ℤ)
    {r : ℕ} [NeZero r]
    (φ : Module.Basis (Fin r) ℂ HC) (degree : Fin r → ℕ)
    (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (unitIndex : Fin r) (hunit : degree unitIndex = 0)
    (hone : φ unitIndex = (1 : HC))
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜)
    (U : Finset (Fin r ×ₗ (ℕ ×ₗ ℤ)))
    (u : (qrrAdmissibleCompletion Y 𝒜 h𝒜 (bulkPos (U := U)) bulkPos_strictMono
      (bulkWeightOfFinset degree U)).admissibleInputs) :
    let hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (degree i) :=
      fun i => by rw [hcls i]; exact DirectSum.lof_mem_summand (degree i) (cls i)
    let D := effectiveNumericalCurveClasses Y.over.hom
    let B := Fin r ×ₗ (ℕ ×ₗ ℤ)
    let ω := energyOnEffectiveNumericalClasses Y.over.hom 𝒜
    let w := bulkWeightOfFinset degree U
    let pos := bulkPos (U := U)
    let ord := qrrNormalizedTwist Y 𝒜 h𝒜 pos bulkPos_strictMono w ∅ (Finset.notMem_empty 0)
      (fun α => False.elim (Finset.notMem_empty α.1 α.2))
    let P := ord.jFunction φ degree hφ u
    let emb := Function.Embedding.subtype (· ∈ U)
    let off (d : D) (m : B →₀ ℕ) :=
      rd d - m.sum (fun b k => (k : ℤ) * bulkLam b)
    let θ (b : B) := (degree (ofLex b).1 : ℤ)
    let wt (x : D × ℤ) (m : B →₀ ℕ) :=
      2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) x.1 - 2 * x.2 +
      m.sum (fun b k => (k : ℤ) * (2 - θ b - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
    ∃ (g : D → (↥U →₀ ℕ) → LaurentSeries (LaurentPolynomial HC))
      (t : D × ℤ → (↥U →₀ ℕ) → HC) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial HC),
      (∀ d m, (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) → g d m = 0) ∧
      (∀ (d : D) (m : ↥U →₀ ℕ), ¬ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
        ∃ (even : {u // Even (w u)} →₀ ℕ) (odd : Finset {u // Odd (w u)}),
        (∀ u h, even ⟨u,h⟩ = m u) ∧
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ odd then 1 else 0) ∧
        (∀ (L : ℕ) (k : ℤ) (b : Fin r),
        ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D w,
          Ideal.Quotient.mk (filtration ω w pos n) f =
            loopCoord ω w pos φ n k b (P.1 n) →
          (polyBasis D w).repr f ((L,d),(even,odd)) =
            (a : ℂ) ^ ((L : ℤ) - m.sum (fun u c => (c : ℤ) * bulkLam u.1)) *
              φ.repr (((g d m).coeff (L + off d (m.embDomain emb))).coeff (k-1)) b)) ∧
      (∀ d m j, j < off d (m.embDomain emb) → (g d m).coeff j = 0) ∧
      t 0 0 = 0 ∧ v 0 0 = 1 ∧
      (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) → t x m = 0 ∧ v x m = 0) ∧
      (∀ x m, (∀ n : ℕ, (t x m) n ≠ 0 → (n : ℤ) + wt x (m.embDomain emb) = 2) ∧
        ∀ k n : ℕ, ((v x m).coeff k) n ≠ 0 →
          (n : ℤ) + 2 * (k : ℤ) + wt x (m.embDomain emb) = 0) ∧
      OrdinaryFourierSolutionValue Y (fun b : ↥U => θ b.1) (fun d => (d, (0 : ℤ)))
        (fun _ => 1) t v
        (fun x m p => ((g x.1 m).coeff (x.2 + off x.1 (m.embDomain emb))).coeff p) := by
  intro hφ D B ω w pos ord P emb off θ wt
  obtain ⟨y,hy,hcoord⟩ := lineQrrOrdinary_coordinates Y φ degree hφ 𝒜 h𝒜 U u
  let out (x : D × ℤ) (m : ↥U →₀ ℕ) (p : ℤ) := (y x m).coeff p
  have hz (x : D × ℤ) (m : ↥U →₀ ℕ)
      (h : x.2 < 0 ∨ ∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) (p : ℤ) : out x m p = 0 := by
    unfold out
    rw [hy x m h]
    rfl
  have hc := masterCenterGaussian_ordinary Y 𝒜 h𝒜 φ degree hφ U u out hz
  obtain ⟨t,v,ht,hv,hs,hw,hval⟩ := hc (by
    intro d L p b m e s he hs
    obtain ⟨N,hN⟩ := hcoord d L m e s he hs
    refine ⟨N,fun n hn f hf => ?_⟩
    have hh := hN n hn (p+1) b f hf
    rw [add_sub_cancel_right] at hh
    exact hh)
  let lam (m : ↥U →₀ ℕ) := m.sum (fun u c => (c : ℤ) * bulkLam u.1)
  let χ (x : D × ℤ) (m : ↥U →₀ ℕ) := (a : ℂ) ^ (lam m - x.2)
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have χ0 : χ 0 0 = 1 := by simp [χ,lam]
  have χd (d : D) : χ (d,0) 0 = 1 := by simp [χ,lam]
  have χadd (x y : D × ℤ) (m n : ↥U →₀ ℕ) : χ (x+y) (m+n) = χ x m * χ y n := by
    have hl : lam (m+n) = lam m + lam n :=
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_mul])
    unfold χ
    rw [hl,Prod.snd_add,← zpow_add₀ hn]
    congr 1
    omega
  let g (d : D) (m : ↥U →₀ ℕ) : LaurentSeries (LaurentPolynomial HC) :=
    ⟨fun j => χ (d,j-off d (m.embDomain emb)) m • y (d,j-off d (m.embDomain emb)) m,by
      apply Set.IsWF.isPWO
      apply BddBelow.isWF
      refine ⟨off d (m.embDomain emb),?_⟩
      intro j hj
      by_contra! h
      apply hj
      dsimp only
      rw [hy _ _ (Or.inl (sub_neg.mpr h)),smul_zero]⟩
  have hg (d : D) (m : ↥U →₀ ℕ) (j : ℤ) :
      (g d m).coeff (j + off d (m.embDomain emb)) = χ (d,j) m • y (d,j) m := by
    dsimp only [g]
    rw [add_sub_cancel_right]
  refine ⟨g,fun x m => χ x m • t x m,fun x m => χ x m • v x m,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d m h
    apply HahnSeries.ext
    funext j
    dsimp only [g]
    rw [hy _ _ (Or.inr h),smul_zero]
    rfl
  · intro d m h
    obtain ⟨e,s,hgood,_⟩ := lineBulkIndex degree U m
    obtain ⟨he,hodd⟩ := hgood h
    refine ⟨e,s,he,hodd,?_⟩
    intro L k b
    obtain ⟨N,hN⟩ := hcoord d L m e s he hodd
    refine ⟨N,fun n hn' f hf => ?_⟩
    rw [hN n hn' k b f hf,hg,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,map_smul,
      Finsupp.smul_apply,smul_eq_mul,← mul_assoc]
    change _ = (a : ℂ) ^ ((L : ℤ) - lam m) * (a : ℂ) ^ (lam m - L) * _
    rw [← zpow_add₀ hn,sub_add_sub_cancel,sub_self,zpow_zero,one_mul]
  · intro d m j h
    dsimp only [g]
    rw [hy _ _ (Or.inl (sub_neg.mpr h)),smul_zero]
  · dsimp only
    rw [ht,smul_zero]
  · dsimp only
    rw [χ0,one_smul,hv,map_one]
  · intro x m h
    dsimp only
    rw [(hs x m h).1,(hs x m h).2,smul_zero,smul_zero]
    exact ⟨rfl,rfl⟩
  · intro x m
    have hh := hw x m
    dsimp only at hh
    rw [actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree] at hh
    constructor
    · intro n h
      by_contra hne
      apply h
      rw [DirectSum.smul_apply,hh.1 n hne,smul_zero]
    · intro k n h
      by_contra hne
      apply h
      rw [Polynomial.coeff_smul,DirectSum.smul_apply,hh.2 k n hne,smul_zero]
  · have h := ordinaryFourierSolutionValue_character Y (fun b : ↥U => θ b.1)
      (fun d => (d,(0 : ℤ))) (fun _ => 1) t v out hval χ χ0 χadd χd
    have heq : (fun (x : D × ℤ) (m : ↥U →₀ ℕ) p =>
        ((g x.1 m).coeff (x.2 + off x.1 (m.embDomain emb))).coeff p) =
        (fun x m p => χ x m • out x m p) := by
      funext x m p
      rw [hg,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
    exact heq.symm ▸ h
end HodgeAtoms
