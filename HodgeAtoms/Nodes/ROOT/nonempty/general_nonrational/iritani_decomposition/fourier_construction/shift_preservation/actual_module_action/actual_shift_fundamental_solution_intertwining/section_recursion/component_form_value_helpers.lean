module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.freeLineEuler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.pair_top_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.hodge_type_of_pairing_orthogonality
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.RingTheory.GradedAlgebra.DirectSum
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import TauCeti.RingTheory.GradedAlgebra.FiniteType

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- Specialisation at `(c₁, c₂)` of loop Borel cohomology classes on a trivial-action space:
the ℂ-algebra map `H^*_{T×ℂˣ}(Y; ℂ) → H^*(Y; ℂ)` sending `λ ↦ c₁`, `z ↦ c₂` and fixing
ordinary classes, via the polynomial presentation of the trivial action. -/
def seidelSpecHom (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (c₁ c₂ : ℤ) :
    BorelLoopCohomologyRing Y ℂ →+* OrdinaryCohomologyRing Y ℂ :=
  (Polynomial.eval₂RingHom' (RingHom.id (OrdinaryCohomologyRing Y ℂ)) ((c₂ : ℂ) • 1)
    (fun a => by
      rw [← Algebra.algebraMap_eq_smul_one (c₂ : ℂ)]
      exact (Algebra.commutes _ _).symm)).comp
    (Polynomial.mapRingHom
      ((Polynomial.eval₂RingHom' (RingHom.id (OrdinaryCohomologyRing Y ℂ))
        (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ) (c₁ : ℂ))
        (fun a => (Algebra.commutes _ _).symm)).comp
        (borelTrivialActionPolynomialEquiv Y htriv).symm.toRingHom))

/-- The evaluation-at-`c₁` map on Borel classes of a trivial-action space. -/
theorem seidelSpecHom_C_ordinary (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (c₁ c₂ : ℤ)
    (x : OrdinaryCohomologyRing Y ℂ) :
    seidelSpecHom Y htriv c₁ c₂
        (Polynomial.C (ordinaryToBorelCohomology Y htriv x)) = x := by
  have hsymm : (borelTrivialActionPolynomialEquiv Y htriv).symm
      (ordinaryToBorelCohomology Y htriv x) = Polynomial.C x := by
    rw [RingEquiv.symm_apply_eq]
    exact ((borelTrivialActionPolynomialEquiv_spec Y htriv).1 x).symm
  simp [seidelSpecHom, hsymm]

/-- Specialisation sends the constant equivariant parameter `λ` to `c₁`. -/
theorem seidelSpecHom_C_lambda (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (c₁ c₂ : ℤ) :
    seidelSpecHom Y htriv c₁ c₂ (Polynomial.C (borelLambda Y ℂ)) = (c₁ : ℂ) • 1 := by
  have hsymm : (borelTrivialActionPolynomialEquiv Y htriv).symm (borelLambda Y ℂ) =
      Polynomial.X := by
    rw [RingEquiv.symm_apply_eq]
    exact ((borelTrivialActionPolynomialEquiv_spec Y htriv).2).symm
  have h1 : seidelSpecHom Y htriv c₁ c₂ (Polynomial.C (borelLambda Y ℂ)) =
      algebraMap ℂ (OrdinaryCohomologyRing Y ℂ) (c₁ : ℂ) := by
    simp [seidelSpecHom, hsymm]
  rw [h1, Algebra.algebraMap_eq_smul_one]

/-- Specialisation sends the loop parameter `z` to `c₂`. -/
theorem seidelSpecHom_X (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (c₁ c₂ : ℤ) :
    seidelSpecHom Y htriv c₁ c₂ Polynomial.X = (c₂ : ℂ) • 1 := by
  simp [seidelSpecHom]

/-- Specialisation of a constant Borel class is evaluation of its polynomial presentation
at `c₁`. -/
theorem seidelSpecHom_C (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (c₁ c₂ : ℤ)
    (V : BorelCohomologyRing Y ℂ) :
    seidelSpecHom Y htriv c₁ c₂ (Polynomial.C V) =
      ((borelTrivialActionPolynomialEquiv Y htriv).symm V).eval
        (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ) (c₁ : ℂ)) := by
  simp [seidelSpecHom, Polynomial.eval₂_eq_eval_map]

/-- Specialisation of a scalar polynomial in `λ` and `z` is its evaluation at `(c₁, c₂)`. -/
theorem seidelSpecHom_algebraMap (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (c₁ c₂ : ℤ) (p : P) :
    seidelSpecHom Y htriv c₁ c₂ (algebraMap P (BorelLoopCohomologyRing Y ℂ) p) =
      (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) p) • 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [borelLoopAlgebra_algebraMap_C, seidelSpecHom_C]
    have hsymm : (borelTrivialActionPolynomialEquiv Y htriv).symm
        (algebraMap ℂ (BorelCohomologyRing Y ℂ) c) =
        Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ) c) := by
      rw [RingEquiv.symm_apply_eq, (borelTrivialActionPolynomialEquiv_spec Y htriv).1,
        (ordinaryToBorelCohomology Y htriv).commutes c]
    rw [hsymm]
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, add_smul]
  | mul_X p i ih =>
    have hXtrue : algebraMap P (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.X true) =
        Polynomial.C (borelLambda Y ℂ) :=
      borelLoopParamCenterHom_X_true Y _
    have hX : algebraMap P (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.X i) =
        if i then Polynomial.C (borelLambda Y ℂ) else Polynomial.X := by
      cases i <;> simp [hXtrue, borelLoopAlgebra_algebraMap_X_false]
    have hXi : (MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
        (MvPolynomial.X i)) = if i then (c₁ : ℂ) else (c₂ : ℂ) := by
      cases i <;> simp
    rw [map_mul, map_mul, ih, hX, map_mul, hXi]
    cases i with
    | false =>
      simp only [Bool.false_eq_true, ite_false, seidelSpecHom_X, smul_mul_smul, mul_one]
    | true =>
      simp only [eq_self_iff_true, ite_true, seidelSpecHom_C_lambda, smul_mul_smul, mul_one]

/-- Specialisation of a λ-translated constant class is evaluation at `c₁ - k c₂`. -/
theorem seidelSpecHom_translate_C (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (k c₁ c₂ : ℤ)
    (Tk : BorelLoopCohomologyRing Y ℂ →+* BorelLoopCohomologyRing Y ℂ)
    (hTkOrd : ∀ x : OrdinaryCohomologyRing Y ℂ,
      Tk (Polynomial.C (ordinaryToBorelCohomology Y htriv x)) =
        Polynomial.C (ordinaryToBorelCohomology Y htriv x))
    (hTkLam : Tk (Polynomial.C (borelLambda Y ℂ)) =
      Polynomial.C (borelLambda Y ℂ) - (k : ℂ) • Polynomial.X)
    (p : Polynomial (OrdinaryCohomologyRing Y ℂ)) :
    seidelSpecHom Y htriv c₁ c₂
        (Tk (Polynomial.C (borelTrivialActionPolynomialEquiv Y htriv p))) =
      p.eval (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ)
        ((c₁ : ℂ) - (k : ℂ) * (c₂ : ℂ))) := by
  induction p using Polynomial.induction_on with
  | C x =>
    rw [(borelTrivialActionPolynomialEquiv_spec Y htriv).1, hTkOrd,
      seidelSpecHom_C_ordinary]
    simp
  | add p q hp hq =>
    rw [map_add, Polynomial.C_add, map_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a _ih =>
    have hspec : seidelSpecHom Y htriv c₁ c₂
        (Polynomial.C (borelLambda Y ℂ) - (k : ℂ) • Polynomial.X) =
        algebraMap ℂ (OrdinaryCohomologyRing Y ℂ) ((c₁ : ℂ) - (k : ℂ) * (c₂ : ℂ)) := by
      have hsmul : (k : ℂ) • Polynomial.X =
          algebraMap ℂ (BorelLoopCohomologyRing Y ℂ) (k : ℂ) * Polynomial.X :=
        Algebra.smul_def _ _
      have halg : seidelSpecHom Y htriv c₁ c₂
          (algebraMap ℂ (BorelLoopCohomologyRing Y ℂ) (k : ℂ)) = (k : ℂ) • 1 := by
        have h1 : algebraMap ℂ (BorelLoopCohomologyRing Y ℂ) (k : ℂ) =
            Polynomial.C (algebraMap ℂ (BorelCohomologyRing Y ℂ) (k : ℂ)) := by
          rw [← borelLoopAlgebra_algebraMap_C Y (k : ℂ),
            ← MvPolynomial.algebraMap_eq (R := ℂ) (σ := Bool)]
          exact IsScalarTower.algebraMap_apply ℂ P (BorelLoopCohomologyRing Y ℂ)
            (k : ℂ)
        rw [h1, seidelSpecHom_C]
        have hsymm : (borelTrivialActionPolynomialEquiv Y htriv).symm
            (algebraMap ℂ (BorelCohomologyRing Y ℂ) (k : ℂ)) =
            Polynomial.C (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ) (k : ℂ)) := by
          rw [RingEquiv.symm_apply_eq, (borelTrivialActionPolynomialEquiv_spec Y htriv).1,
            (ordinaryToBorelCohomology Y htriv).commutes]
        rw [hsymm]
        simp only [Polynomial.eval_C]
        rw [Algebra.algebraMap_eq_smul_one]
      rw [map_sub, seidelSpecHom_C_lambda, hsmul, map_mul, halg, seidelSpecHom_X]
      simp only [Algebra.algebraMap_eq_smul_one, sub_smul, smul_mul_smul, mul_one]
    have hequiv : borelTrivialActionPolynomialEquiv Y htriv
        (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        ordinaryToBorelCohomology Y htriv a * borelLambda Y ℂ ^ (n + 1) := by
      rw [map_mul, map_pow,
        (borelTrivialActionPolynomialEquiv_spec Y htriv).1,
        (borelTrivialActionPolynomialEquiv_spec Y htriv).2]
    rw [hequiv, Polynomial.C_mul, Polynomial.C_pow, map_mul, map_pow, hTkOrd, hTkLam,
      map_mul, map_pow, seidelSpecHom_C_ordinary, hspec, Polynomial.eval_C_mul,
      ← one_mul (Polynomial.X ^ (n + 1)), Polynomial.eval_mul_X_pow,
      Polynomial.eval_one, one_mul]

/-- Every loop Borel class on a trivial-action space expands as a finite sum of pure
tensors in the parameter ring and ordinary cohomology, compatibly with specialisation. -/
theorem seidelBorelLoop_expand (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x)
    (π : BorelLoopCohomologyRing Y ℂ) :
    ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
      borelLoopToRational Y π =
        (s.map (fun t => trivialActionLocalizedHom Y htriv
          (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
      ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ π =
        (s.map (fun t => (MvPolynomial.eval
          (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
  have hHomMul : ∀ (p q : P) (x y : OrdinaryCohomologyRing Y ℂ),
      trivialActionLocalizedHom Y htriv (algebraMap P A p ⊗ₜ[ℂ] x) *
        trivialActionLocalizedHom Y htriv (algebraMap P A q ⊗ₜ[ℂ] y) =
      trivialActionLocalizedHom Y htriv (algebraMap P A (p * q) ⊗ₜ[ℂ] (x * y)) := by
    intro p q x y
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul (algebraMap P A)]
  have hmul_sum : ∀ {α L : Type} [Semiring L] (s : Multiset α) (f : α → L) (b : L),
      b * (s.map f).sum = (s.map (fun x => b * f x)).sum := by
    intro α L _ s f b
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
        mul_add, ih]
  have hsum_mul : ∀ {α β L : Type} [Semiring L] (s₁ : Multiset α) (s₂ : Multiset β)
      (f : α → L) (g : β → L),
      ((s₁.map f).sum) * ((s₂.map g).sum) =
        (((s₁ ×ˢ s₂).map (fun pr => f pr.1 * g pr.2)).sum) := by
    intro α β L _ s₁ s₂ f g
    induction s₁ using Multiset.induction with
    | empty => simp [SProd.sprod, Multiset.product]
    | cons a s ih =>
      rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add,
        Multiset.map_cons, Multiset.sum_cons, add_mul, ih, Multiset.map_map]
      simp only [Function.comp_def]
      rw [← hmul_sum]
  have hAdd : ∀ {π₁ π₂ : BorelLoopCohomologyRing Y ℂ},
      (∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y π₁ =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ π₁ =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum) →
      (∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y π₂ =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ π₂ =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum) →
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y (π₁ + π₂) =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ (π₁ + π₂) =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    intro π₁ π₂ h₁ h₂
    obtain ⟨s₁, hs₁r, hs₁s⟩ := h₁
    obtain ⟨s₂, hs₂r, hs₂s⟩ := h₂
    refine ⟨s₁ + s₂, ?_, fun c₁ c₂ => ?_⟩
    · rw [map_add, hs₁r, hs₂r, Multiset.map_add, Multiset.sum_add]
    · rw [map_add, hs₁s c₁ c₂, hs₂s c₁ c₂, Multiset.map_add, Multiset.sum_add]
  have hMul : ∀ {π₁ π₂ : BorelLoopCohomologyRing Y ℂ},
      (∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y π₁ =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ π₁ =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum) →
      (∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y π₂ =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ π₂ =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum) →
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y (π₁ * π₂) =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ (π₁ * π₂) =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    intro π₁ π₂ h₁ h₂
    obtain ⟨s₁, hs₁r, hs₁s⟩ := h₁
    obtain ⟨s₂, hs₂r, hs₂s⟩ := h₂
    refine ⟨(s₁ ×ˢ s₂).map (fun pr => (pr.1.1 * pr.2.1, pr.1.2 * pr.2.2)), ?_,
      fun c₁ c₂ => ?_⟩
    · rw [borelLoopToRational_mul, hs₁r, hs₂r, hsum_mul, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      rintro ⟨⟨p, x⟩, q, y⟩ _
      exact hHomMul p q x y
    · rw [map_mul, hs₁s c₁ c₂, hs₂s c₁ c₂, hsum_mul, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      rintro ⟨⟨p, x⟩, q, y⟩ _
      show (MvPolynomial.eval _ p • x) * (MvPolynomial.eval _ q • y) =
        MvPolynomial.eval _ (p * q) • (x * y)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← map_mul]
  have hC_ord : ∀ x : OrdinaryCohomologyRing Y ℂ,
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y (Polynomial.C (ordinaryToBorelCohomology Y htriv x)) =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂
            (Polynomial.C (ordinaryToBorelCohomology Y htriv x)) =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    intro x
    refine ⟨{(1, x)}, ?_, fun c₁ c₂ => ?_⟩
    · simp [borelLoopToRational_C_ordinary]
    · simp [seidelSpecHom_C_ordinary]
  have hC_lam :
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y (Polynomial.C (borelLambda Y ℂ)) =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ (Polynomial.C (borelLambda Y ℂ)) =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    have hHom : trivialActionLocalizedHom Y htriv
        (algebraMap P A (MvPolynomial.X true) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing Y ℂ)) =
        localizedLambda Y := by
      rw [(trivialActionLocalizedHom_spec Y htriv).1]
      simp only [map_one, Polynomial.C_1]
      change algebraMap P A (MvPolynomial.X true) ⊗ₜ[P]
          (1 : BorelLoopCohomologyRing Y ℂ) = localizedLambda Y
      rw [localizedLambda_def, IsScalarTower.algebraMap_apply P A
        (LocalizedBorelLoopCohomology Y ℂ)]
      rfl
    refine ⟨{(MvPolynomial.X true, 1)}, ?_, fun c₁ c₂ => ?_⟩
    · rw [borelLoopToRational_C_lambda]
      simp [hHom]
    · simp [seidelSpecHom_C_lambda]
  have hX_base :
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y Polynomial.X =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ Polynomial.X =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    have hHom : trivialActionLocalizedHom Y htriv
        (algebraMap P A (MvPolynomial.X false) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing Y ℂ)) =
        localizedZ Y := by
      rw [(trivialActionLocalizedHom_spec Y htriv).1]
      simp only [map_one, Polynomial.C_1]
      change algebraMap P A (MvPolynomial.X false) ⊗ₜ[P]
          (1 : BorelLoopCohomologyRing Y ℂ) = localizedZ Y
      rw [localizedZ_def, IsScalarTower.algebraMap_apply P A
        (LocalizedBorelLoopCohomology Y ℂ)]
      rfl
    refine ⟨{(MvPolynomial.X false, 1)}, ?_, fun c₁ c₂ => ?_⟩
    · rw [borelLoopToRational_X]
      simp [hHom]
    · simp [seidelSpecHom_X]
  have hPow : ∀ (π : BorelLoopCohomologyRing Y ℂ) (n : ℕ),
      (∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y π =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ π =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum) →
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y (π ^ n) =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ (π ^ n) =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    intro π n hπ
    induction n with
    | zero =>
      refine ⟨{(1, 1)}, ?_, fun c₁ c₂ => ?_⟩
      · simp only [pow_zero, Multiset.map_singleton, Multiset.sum_singleton]
        rw [borelLoopToRational_apply_one, (trivialActionLocalizedHom_spec Y htriv).1]
        simp
      · simp [pow_zero, Multiset.map_singleton, Multiset.sum_singleton]
    | succ n ih =>
      rw [pow_succ]
      exact hMul ih hπ
  have hC_all : ∀ V : BorelCohomologyRing Y ℂ,
      ∃ s : Multiset (P × OrdinaryCohomologyRing Y ℂ),
        borelLoopToRational Y (Polynomial.C V) =
          (s.map (fun t => trivialActionLocalizedHom Y htriv
            (algebraMap P A t.1 ⊗ₜ[ℂ] t.2))).sum ∧
        ∀ c₁ c₂ : ℤ, seidelSpecHom Y htriv c₁ c₂ (Polynomial.C V) =
          (s.map (fun t => (MvPolynomial.eval
            (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ)) t.1) • t.2)).sum := by
    intro V
    obtain ⟨p, rfl⟩ := (borelTrivialActionPolynomialEquiv Y htriv).surjective V
    induction p using Polynomial.induction_on with
    | C x =>
      rw [(borelTrivialActionPolynomialEquiv_spec Y htriv).1]
      exact hC_ord x
    | add p q hp hq =>
      rw [map_add, Polynomial.C_add]
      exact hAdd hp hq
    | monomial n a _ih =>
      have hequiv : borelTrivialActionPolynomialEquiv Y htriv
          (Polynomial.C a * Polynomial.X ^ (n + 1)) =
          ordinaryToBorelCohomology Y htriv a * borelLambda Y ℂ ^ (n + 1) := by
        rw [map_mul, map_pow,
          (borelTrivialActionPolynomialEquiv_spec Y htriv).1,
          (borelTrivialActionPolynomialEquiv_spec Y htriv).2]
      rw [hequiv, Polynomial.C_mul, Polynomial.C_pow]
      exact hMul (hC_ord a) (hPow _ (n + 1) hC_lam)
  induction π using Polynomial.induction_on with
  | C V => exact hC_all V
  | add π₁ π₂ ih₁ ih₂ => exact hAdd ih₁ ih₂
  | monomial n a _ih =>
    exact hMul (hC_all a) (hPow Polynomial.X (n + 1) hX_base)
/-- The QRR integral form agrees with the ordinary complex integral at any smooth
relative dimension. -/
theorem seidelCohomologyForm_eq_ordinaryIntegral (F : SmoothProjectiveComplexVariety) (n : ℕ)
    [SmoothOfRelativeDimension n F.over.hom]
    (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    letI : ChartedSpace (Fin (2 * n) → ℝ) (ComplexPoint F.over) :=
      complexChartRealCharts n _
    QRR.cohomologyForm F x =
      ordinaryComplexIntegral (ComplexPoint F.over) (2 * n)
        (complexChartTauOrientationData n (ComplexPoint F.over)) x := by
  have hn : TopologicalSpace.dim F.over.left = n :=
    SmoothOfRelativeDimension.dim_eq F.over.hom n
  subst hn
  letI : ChartedSpace (Fin (2 * TopologicalSpace.dim F.over.left) → ℝ)
      (ComplexPoint F.over) := complexChartRealCharts _ _
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of q α =>
    by_cases hq : q = 2 * TopologicalSpace.dim F.over.left
    · subst hq
      have h1 : QRR.cohomologyForm F
          (DirectSum.of (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
            (2 * TopologicalSpace.dim F.over.left) α) =
          tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (1 : _)
            (DirectSum.of (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
              (2 * TopologicalSpace.dim F.over.left) α) := by
        conv_lhs => rw [← one_mul (DirectSum.of
          (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
            (2 * TopologicalSpace.dim F.over.left) α)]
        rw [QRR.cohomologyForm_mul]
      rw [h1, tauCetiPoincarePairing_apply, one_mul]
      have h2 := ordinaryPoincarePairing_top_one_eq_complexIntegral F α
      have h3 := ordinaryPoincarePairing_eq_tauCeti F
        (DirectSum.of (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
          (2 * TopologicalSpace.dim F.over.left) α) 1
      rw [tauCetiPoincarePairing_apply, mul_one] at h3
      rw [← h2, h3]
    · have h1 : QRR.cohomologyForm F
          (DirectSum.of (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) q α) =
          tauCetiPoincarePairing (TopologicalSpace.dim F.over.left) F.over (1 : _)
            (DirectSum.of (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) q α) := by
        conv_lhs => rw [← one_mul (DirectSum.of
          (fun j : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) q α)]
        rw [QRR.cohomologyForm_mul]
      rw [h1, ordinaryComplexIntegral_of_ne _ _ _ hq]
      haveI : ∀ i, Module ℂ (QRR.cohomologyPart F i) := fun i => inferInstance
      have hmem : (1 : QRR.CohomologyRing F) ∈
          DirectSum.summand ℂ (QRR.cohomologyPart F) 0 :=
        SetLike.GradedOne.one_mem
      rw [DirectSum.summand_def] at hmem
      obtain ⟨u, hu⟩ := hmem
      rw [← hu, ← DirectSum.lof_eq_of ℂ ℕ (QRR.cohomologyPart F) q α]
      exact (gradedPoincarePairing_nondeg_and_deg F
        (TopologicalSpace.dim F.over.left)).2 0 q u α (by omega)

/-- Even-degree ordinary classes are central. -/
theorem seidelOrdinary_even_commute (F : SmoothProjectiveComplexVariety) (d : ℕ)
    (α : (TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d))
    (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) * x =
      x * (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | of q β =>
    have hk := singularCohomology_of_mul_of_koszul (TopCat.of (ComplexPoint F.over)) ℂ β α
    have hnotodd : ¬ Odd ((2 * d : ℕ) : ℤ) := by
      rw [Int.odd_natCast, Nat.not_odd_iff_even]
      exact even_two_mul d
    rw [ite_eq_right (fun h => hnotodd h.2), one_zsmul] at hk
    exact hk.symm

/-- The Euler polynomial of a bundle `U` evaluated at a scalar `t` in ordinary cohomology:
`∑ i, t^(r-i) • c_i(U)` where `r` is the rank and `c_i` are the singular Chern classes. -/
noncomputable def seidelEulerVal (F : SmoothProjectiveComplexVariety)
    (U : FiniteLocallyFreeSheaf F.scheme) (t : ℂ) :
    OrdinaryCohomologyRing (ComplexPoint F.over) ℂ :=
  ∑ i ∈ Finset.range (U.rank (genericPoint F.scheme) + 1),
    (t ^ (U.rank (genericPoint F.scheme) - i)) •
      (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i)
        ((algebraicBundleSingularChernCharacter F.over (U.rank (genericPoint F.scheme))
          ⟨U, isConstantRank_rank_genericPoint U⟩ ℂ).1 i))

/-- The Euler evaluation is a unit at every nonzero scalar: the leading term is a nonzero
scalar and the positive-degree tail is nilpotent. -/
theorem seidelEulerVal_isUnit (F : SmoothProjectiveComplexVariety)
    (U : FiniteLocallyFreeSheaf F.scheme) {t : ℂ} (ht : t ≠ 0) :
    IsUnit (seidelEulerVal F U t) := by
  classical
  set r := U.rank (genericPoint F.scheme) with hrdef
  set chN : ℕ → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ := fun i =>
    DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i)
      ((algebraicBundleSingularChernCharacter F.over r
        ⟨U, isConstantRank_rank_genericPoint U⟩ ℂ).1 i) with hchN
  have h0 : chN 0 = 1 := by
    have h := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over r
      ⟨U, isConstantRank_rank_genericPoint U⟩
    simpa [hchN] using h
  have hnilp : ∀ i : ℕ, 0 < i → IsNilpotent (chN i) := by
    intro i hi
    refine ⟨2 * TopologicalSpace.dim F.over.left + 1, ?_⟩
    show (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i)
        ((algebraicBundleSingularChernCharacter F.over r
          ⟨U, isConstantRank_rank_genericPoint U⟩ ℂ).1 i)) ^
        (2 * TopologicalSpace.dim F.over.left + 1) = 0
    rw [DirectSum.ofPow]
    refine HodgeAtoms.QRR.cohomology_eq_zero F _ ?_ _ (DirectSum.of_mem_summand _ _)
    rw [smul_eq_mul]
    nlinarith [hi]
  have hcentre : ∀ i : ℕ, ∀ x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ,
      chN i * x = x * chN i := by
    intro i x
    exact seidelOrdinary_even_commute F i _ x
  have htermnilp : ∀ i : ℕ, 0 < i → IsNilpotent ((t ^ (r - i)) • chN i) := by
    intro i hi
    obtain ⟨N, hN⟩ := hnilp i hi
    refine ⟨N, ?_⟩
    rw [smul_pow, hN, smul_zero]
  have hcomm : ∀ i j : ℕ, Commute ((t ^ (r - i)) • chN i) ((t ^ (r - j)) • chN j) := by
    intro i j
    show ((t ^ (r - i)) • chN i) * ((t ^ (r - j)) • chN j) =
      ((t ^ (r - j)) • chN j) * ((t ^ (r - i)) • chN i)
    calc ((t ^ (r - i)) • chN i) * ((t ^ (r - j)) • chN j)
        = (t ^ (r - i)) • (chN i * ((t ^ (r - j)) • chN j)) := smul_mul_assoc _ _ _
      _ = (t ^ (r - i)) • ((t ^ (r - j)) • (chN i * chN j)) := by rw [mul_smul_comm]
      _ = ((t ^ (r - i)) * (t ^ (r - j))) • (chN i * chN j) := smul_smul _ _ _
      _ = ((t ^ (r - j)) * (t ^ (r - i))) • (chN j * chN i) := by
          rw [hcentre i (chN j), mul_comm]
      _ = (t ^ (r - j)) • ((t ^ (r - i)) • (chN j * chN i)) := (smul_smul _ _ _).symm
      _ = (t ^ (r - j)) • (chN j * ((t ^ (r - i)) • chN i)) := by rw [mul_smul_comm]
      _ = ((t ^ (r - j)) • chN j) * ((t ^ (r - i)) • chN i) :=
          (smul_mul_assoc _ _ _).symm
  have htailnilp : IsNilpotent
      (∑ i ∈ (Finset.range (r + 1)).erase 0, (t ^ (r - i)) • chN i) := by
    have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i ≠ 0) →
        IsNilpotent (∑ i ∈ s, (t ^ (r - i)) • chN i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self a s))
        have hmem : ∀ i ∈ s, i ≠ 0 :=
          fun i hi => hs i (Finset.mem_insert_of_mem hi)
        have hcomm_sum : Commute ((t ^ (r - a)) • chN a)
            (∑ i ∈ s, (t ^ (r - i)) • chN i) :=
          Commute.sum_right s _ ((t ^ (r - a)) • chN a) (fun i _ => hcomm a i)
        exact hcomm_sum.isNilpotent_add (htermnilp a ha0) (ih hmem)
    exact hsum _ (fun i hi => (Finset.mem_erase.mp hi).1)
  have hsplit : seidelEulerVal F U t =
      algebraMap ℂ (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) (t ^ r) +
        ∑ i ∈ (Finset.range (r + 1)).erase 0, (t ^ (r - i)) • chN i := by
    have h := (Finset.add_sum_erase (Finset.range (r + 1))
      (fun i => (t ^ (r - i)) • chN i) (Finset.mem_range.mpr (Nat.succ_pos r))).symm
    show (∑ i ∈ Finset.range (r + 1), (t ^ (r - i)) • chN i) = _
    rw [h]
    congr 1
    simp only [Nat.sub_zero, h0, ← Algebra.algebraMap_eq_smul_one]
  rw [hsplit]
  exact htailnilp.isUnit_add_left_of_commute
    ((isUnit_iff_ne_zero.mpr (pow_ne_zero r ht)).map (algebraMap ℂ _))
    (Algebra.commutes _ _).symm

theorem seidelEulerVal_rank_one (F : SmoothProjectiveComplexVariety)
    (U : FiniteLocallyFreeSheaf F.scheme)
    (hrank : U.rank (genericPoint F.scheme) = 1) (t : ℂ) :
    seidelEulerVal F U t = t • 1 +
      DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        ((algebraicBundleSingularChernCharacter F.over (U.rank (genericPoint F.scheme))
          ⟨U, isConstantRank_rank_genericPoint U⟩ ℂ).1 1) := by
  have h0 := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over _
    ⟨U, isConstantRank_rank_genericPoint U⟩
  unfold seidelEulerVal
  have hrange : Finset.range (U.rank (genericPoint F.scheme) + 1) = Finset.range 2 := by
    rw [hrank]
  rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero, zero_add, Nat.sub_zero]
  rw [h0]
  have ht1 : t ^ (U.rank (genericPoint F.scheme)) = t := by rw [hrank, pow_one]
  have ht0 : U.rank (genericPoint F.scheme) - 1 = 0 := by rw [hrank]
  rw [ht1, ht0]
  simp

theorem seidelEulerVal_free_punit (F : SmoothProjectiveComplexVariety) (t : ℂ) :
    seidelEulerVal F (FiniteLocallyFreeSheaf.free F.scheme PUnit) t = t • 1 := by
  haveI : Nonempty F.scheme := ⟨genericPoint F.scheme⟩
  have hrank : (FiniteLocallyFreeSheaf.free F.scheme PUnit).rank
      (genericPoint F.scheme) = 1 := by
    rw [FiniteLocallyFreeSheaf.rank_free_apply]
    simp
  have h1 : DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
      ((algebraicBundleSingularChernCharacter F.over
        ((FiniteLocallyFreeSheaf.free F.scheme PUnit).rank (genericPoint F.scheme))
        ⟨FiniteLocallyFreeSheaf.free F.scheme PUnit,
          isConstantRank_rank_genericPoint _⟩ ℂ).1 1) = 0 :=
    algebraicBundleSingularChernCharacter_free_punit_c1_zero F.over _
      ⟨FiniteLocallyFreeSheaf.free F.scheme PUnit, isConstantRank_rank_genericPoint _⟩
      (eqToIso (FiniteLocallyFreeSheaf.free_obj F.scheme PUnit))
  rw [seidelEulerVal_rank_one F _ hrank t, h1, add_zero]

theorem seidelEulerVal_free_pempty (F : SmoothProjectiveComplexVariety) (t : ℂ) :
    seidelEulerVal F (FiniteLocallyFreeSheaf.free F.scheme PEmpty) t = 1 := by
  have hrank : (FiniteLocallyFreeSheaf.free F.scheme PEmpty).rank
      (genericPoint F.scheme) = 0 := by
    rw [FiniteLocallyFreeSheaf.rank_free_apply]
    simp
  have h0 := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over _
    ⟨FiniteLocallyFreeSheaf.free F.scheme PEmpty, isConstantRank_rank_genericPoint _⟩
  unfold seidelEulerVal
  have hrange : Finset.range
      ((FiniteLocallyFreeSheaf.free F.scheme PEmpty).rank (genericPoint F.scheme) + 1) =
      Finset.range 1 := by rw [hrank]
  rw [hrange, Finset.sum_range_succ]
  have h0' : (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0)
      ((algebraicBundleSingularChernCharacter F.over
        ((FiniteLocallyFreeSheaf.free F.scheme PEmpty).rank (genericPoint F.scheme))
        ⟨FiniteLocallyFreeSheaf.free F.scheme PEmpty,
          isConstantRank_rank_genericPoint _⟩ ℂ).1 0) = 1 := h0
  simp only [Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.reduceMul]
  rw [h0']
  have ht : t ^ ((FiniteLocallyFreeSheaf.free F.scheme PEmpty).rank
      (genericPoint F.scheme)) = 1 := by
    rw [hrank]
    simp
  rw [ht]
  simp

/-- The tail of a Chern polynomial with vanishing constant-term defect is nilpotent:
its `(dim F + 1)`-st power vanishes by ordinary-degree counting. -/
theorem seidelTail_pow_eq_zero (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x) (r : ℕ)
    (ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (hhom : ∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.1),
      ch i = DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i.1) α)
    :
    ∀ t : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ,
      (∑ i ∈ Finset.univ.erase 0,
        Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv (ch i)) *
          t ^ (r - i.1)) ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
  intro t
  classical
  set term : Fin (r + 1) → BorelLoopCohomologyRing (ComplexPoint F.over) ℂ := fun i =>
    Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv (ch i)) *
      t ^ (r - i.1) with htermdef
  set τ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ :=
    ∑ i ∈ Finset.univ.erase 0, term i with hτdef
  letI : ∀ i, Module ℂ (QRR.cohomologyPart F i) := fun i => inferInstance
  have hBorel : ∀ (d : ℕ)
      (α : (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d))
      (z : BorelCohomologyRing (ComplexPoint F.over) ℂ),
      ordinaryToBorelCohomology (ComplexPoint F.over) htriv
          (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) * z =
        z * ordinaryToBorelCohomology (ComplexPoint F.over) htriv
          (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) := by
    intro d α z
    obtain ⟨p, rfl⟩ := (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
      htriv).surjective z
    rw [← (borelTrivialActionPolynomialEquiv_spec (ComplexPoint F.over)
      htriv).1, ← map_mul, ← map_mul]
    congr 1
    induction p using Polynomial.induction_on with
    | C y =>
      rw [← Polynomial.C_mul, ← Polynomial.C_mul, seidelOrdinary_even_commute F d α y]
    | add p q hp hq => rw [mul_add, add_mul, hp, hq]
    | monomial n a _ih =>
      calc Polynomial.C (DirectSum.of (fun n : ℕ =>
              ((TopCat.of (ComplexPoint F.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) *
            (Polynomial.C a * Polynomial.X ^ (n + 1))
          = (Polynomial.C (DirectSum.of (fun n : ℕ =>
              ((TopCat.of (ComplexPoint F.over)).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) *
              (Polynomial.C a * Polynomial.X ^ n)) * Polynomial.X := by
            rw [pow_succ, mul_assoc, mul_assoc]
        _ = ((Polynomial.C a * Polynomial.X ^ n) *
              Polynomial.C (DirectSum.of (fun n : ℕ =>
                ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α)) *
              Polynomial.X := by rw [_ih]
        _ = (Polynomial.C a * Polynomial.X ^ n) *
              (Polynomial.C (DirectSum.of (fun n : ℕ =>
                ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) *
                Polynomial.X) := mul_assoc _ _ _
        _ = (Polynomial.C a * Polynomial.X ^ n) *
              (Polynomial.X * Polynomial.C (DirectSum.of (fun n : ℕ =>
                ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α)) := by
            rw [← (Polynomial.commute_X _).eq]
        _ = ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) *
              Polynomial.C (DirectSum.of (fun n : ℕ =>
                ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) :=
            (mul_assoc _ _ _).symm
        _ = (Polynomial.C a * Polynomial.X ^ (n + 1)) *
              Polynomial.C (DirectSum.of (fun n : ℕ =>
                ((TopCat.of (ComplexPoint F.over)).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α) := by
            congr 1
            rw [mul_assoc, ← pow_succ]
  have hCcent : ∀ (d : ℕ)
      (α : (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d))
      (x : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ),
      Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv
          (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α)) * x =
        x * Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv
          (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α)) := by
    intro d α x
    set c₀ : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ :=
      Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv
        (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * d) α)) with hc₀
    induction x using Polynomial.induction_on with
    | C z =>
      rw [hc₀, ← Polynomial.C_mul, ← Polynomial.C_mul, hBorel d α z]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | monomial n a _ih =>
      calc c₀ * (Polynomial.C a * Polynomial.X ^ (n + 1))
          = (c₀ * (Polynomial.C a * Polynomial.X ^ n)) * Polynomial.X := by
            rw [pow_succ, mul_assoc, mul_assoc]
        _ = ((Polynomial.C a * Polynomial.X ^ n) * c₀) * Polynomial.X := by rw [_ih]
        _ = (Polynomial.C a * Polynomial.X ^ n) * (c₀ * Polynomial.X) := mul_assoc _ _ _
        _ = (Polynomial.C a * Polynomial.X ^ n) * (Polynomial.X * c₀) := by
            rw [hc₀, ← (Polynomial.commute_X _).eq]
        _ = ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) * c₀ :=
            (mul_assoc _ _ _).symm
        _ = (Polynomial.C a * Polynomial.X ^ (n + 1)) * c₀ := by
            congr 1
            rw [mul_assoc, ← pow_succ]
  have hCch : ∀ (j : Fin (r + 1)) (x : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ),
      Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv (ch j)) * x =
        x * Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv
          (ch j)) := by
    intro j x
    obtain ⟨α, hα⟩ := hhom j
    rw [hα]
    exact hCcent (j.1) α x
  have hexp : ∀ k : ℕ, τ ^ k =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin k => Finset.univ.erase 0),
        ((List.finRange k).map (fun j => term (p j))).prod := by
    intro k
    induction k with
    | zero =>
      have h1 : Fintype.piFinset (fun _ : Fin 0 => Finset.univ.erase (0 : Fin (r + 1))) =
          {fun j => (0 : Fin (r + 1))} := by
        ext p
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _
          exact Subsingleton.elim _ _
        · intro _
          intro j
          exact Fin.elim0 j
      rw [pow_zero, h1]
      simp
    | succ k ih =>
      have hτeq : τ = ∑ i ∈ Finset.univ.erase 0, term i := rfl
      rw [pow_succ', hτeq, ih, Finset.sum_mul_sum]
      symm
      rw [show (∑ i ∈ Finset.univ.erase 0,
            ∑ j ∈ Fintype.piFinset (fun _ : Fin k => Finset.univ.erase 0),
            term i * ((List.finRange k).map (fun j_1 => term (j j_1))).prod) =
          ∑ pr ∈ (Finset.univ.erase 0) ×ˢ
              Fintype.piFinset (fun _ : Fin k => Finset.univ.erase 0),
            term pr.1 * ((List.finRange k).map (fun j => term (pr.2 j))).prod from
          (Finset.sum_product (Finset.univ.erase 0)
              (Fintype.piFinset (fun _ : Fin k => Finset.univ.erase 0))
              (fun pr => term pr.1 *
              ((List.finRange k).map (fun j => term (pr.2 j))).prod)).symm]
      refine Finset.sum_bij (fun q _ => (q 0, fun j => q (Fin.succ j))) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Fintype.mem_piFinset] at hq
        exact Finset.mem_product.mpr
          ⟨hq 0, Fintype.mem_piFinset.mpr (fun j => hq _)⟩
      · intro q₁ _ q₂ _ h
        funext j
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact congrArg Prod.fst h
        · exact congrFun (Prod.ext_iff.mp h).2 j'
      · rintro ⟨i, p⟩ hpr
        rw [Finset.mem_product] at hpr
        refine ⟨Fin.cons i p, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · rw [Fin.cons_zero]
            exact hpr.1
          · rw [Fin.cons_succ]
            exact Fintype.mem_piFinset.mp hpr.2 j'
        · refine Prod.ext_iff.mpr ⟨?_, ?_⟩
          · rfl
          · funext j
            rfl
      · intro q _
        simp only [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
          Function.comp_def]
  rw [hexp]
  apply Finset.sum_eq_zero
  intro p hp
  have hp0 : ∀ j, p j ≠ 0 :=
    fun j => (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hp j)).1
  have hgroup : ∀ l : List (Fin (TopologicalSpace.dim F.over.left + 1)),
      ((l.map (fun j => term (p j))).prod) =
        ((l.map (fun j => Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
          htriv (ch (p j))))).prod) *
        ((l.map (fun j => t ^ (r - (p j).1))).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have hcommC : ∀ (l : List (Fin (TopologicalSpace.dim F.over.left + 1)))
          (x : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ),
          ((l.map (fun j => Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
            htriv (ch (p j))))).prod) * x =
            x * ((l.map (fun j => Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
              htriv (ch (p j))))).prod) := by
        intro l x
        induction l with
        | nil => simp
        | cons b l ihl =>
          simp only [List.map_cons, List.prod_cons]
          rw [mul_assoc, ihl, ← mul_assoc, hCch (p b) x, mul_assoc]
      simp only [List.map_cons, List.prod_cons]
      rw [ih, htermdef]
      rw [mul_assoc, ← mul_assoc (t ^ (r - (p a).1)) _ _, ← hcommC l (t ^ (r - (p a).1)),
        mul_assoc, ← mul_assoc]
  have hCprod : ((List.finRange (TopologicalSpace.dim F.over.left + 1)).map
        (fun j => Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
          htriv (ch (p j))))).prod =
      Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv
        (((List.finRange (TopologicalSpace.dim F.over.left + 1)).map
          (fun j => ch (p j))).prod)) := by
    have hgen : ∀ l : List (Fin (TopologicalSpace.dim F.over.left + 1)),
        ((l.map (fun j => Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
          htriv (ch (p j))))).prod) =
        Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv
          ((l.map (fun j => ch (p j))).prod)) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons]
        rw [ih, ← map_mul Polynomial.C, ← map_mul
          (ordinaryToBorelCohomology (ComplexPoint F.over) htriv)]
    exact hgen _
  have hTprod : ((List.finRange (TopologicalSpace.dim F.over.left + 1)).map
        (fun j => t ^ (r - (p j).1))).prod =
      t ^ (((List.finRange (TopologicalSpace.dim F.over.left + 1)).map
        (fun j => r - (p j).1)).sum) := by
    have hgen : ∀ l : List (Fin (TopologicalSpace.dim F.over.left + 1)),
        ((l.map (fun j => t ^ (r - (p j).1))).prod) =
          t ^ ((l.map (fun j => r - (p j).1)).sum) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [ih, ← pow_add]
    exact hgen _
  have hmem : ∀ l : List (Fin (TopologicalSpace.dim F.over.left + 1)),
      ((l.map (fun j => ch (p j))).prod) ∈
        DirectSum.summand ℂ (QRR.cohomologyPart F)
          (((l.map (fun j => 2 * (p j).1)).sum)) := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact SetLike.GradedOne.one_mem
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine SetLike.mul_mem_graded ?_ ih
      obtain ⟨α, hα⟩ := hhom (p a)
      rw [hα]
      exact DirectSum.of_mem_summand _ _
  have hch0 : ((List.finRange (TopologicalSpace.dim F.over.left + 1)).map
        (fun j => ch (p j))).prod = 0 := by
    refine QRR.cohomology_eq_zero F _ ?_ _ (hmem _)
    have hsumge : ∀ (l : List (Fin (TopologicalSpace.dim F.over.left + 1)))
        (q : Fin (TopologicalSpace.dim F.over.left + 1) → Fin (r + 1)),
        (∀ j ∈ l, q j ≠ 0) →
        2 * l.length ≤ ((l.map (fun j => 2 * (q j).1)).sum) := by
      intro l q hq
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha1 : 1 ≤ (q a).1 :=
          Nat.pos_of_ne_zero (fun h => hq a List.mem_cons_self (Fin.ext h))
        have := ih (fun j hj => hq j (List.mem_cons_of_mem a hj))
        omega
    have hge := hsumge (List.finRange (TopologicalSpace.dim F.over.left + 1)) p
      (fun j _ => hp0 j)
    rw [List.length_finRange] at hge
    omega
  rw [hgroup, hCprod, hTprod, hch0]
  simp

/-- The Euler evaluation unfolds to its defining sum of singular Chern classes. -/
theorem seidelEulerVal_eq (F : SmoothProjectiveComplexVariety)
    (U : FiniteLocallyFreeSheaf F.scheme) (t : ℂ) :
    seidelEulerVal F U t =
      ∑ i ∈ Finset.range (U.rank (genericPoint F.scheme) + 1),
        (t ^ (U.rank (genericPoint F.scheme) - i)) •
          (DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * i)
            ((algebraicBundleSingularChernCharacter F.over (U.rank (genericPoint F.scheme))
              ⟨U, isConstantRank_rank_genericPoint U⟩ ℂ).1 i)) := by
  unfold seidelEulerVal
  rfl
