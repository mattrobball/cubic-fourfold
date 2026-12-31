module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
import HodgeAtoms.Nodes.change.geometric_borel_cor_string_d_zero_nil
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Coefficients of a polynomial functional are read at any larger stage after
multiplying the argument by a power of the variable. -/
theorem dual_eq_of_stage_coeff {H : Type*} [AddCommGroup H] [Module (Polynomial ℂ) H]
    (p q : Module.Dual (Polynomial ℂ) H) (N : ℕ)
    (h : ∀ s, N ≤ s → ∀ y, (p y).coeff s = (q y).coeff s) : p = q := by
  refine LinearMap.ext fun y => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun n => ?_)
  have e := h (n + N) (Nat.le_add_left N n) ((Polynomial.X ^ N : Polynomial ℂ) • y)
  rwa [map_smul, map_smul, smul_eq_mul, smul_eq_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_X_pow_mul] at e

/-- The equivariant string equation in the stable range, read from the ordinary one
on the smooth projective associated bundles. -/
theorem geometricBorelString_stable
    (W : SmoothProjectiveComplexVariety) [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)] (N : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) H) (degree : Fin N → ℕ)
      (_ : ∀ j k, k ≠ degree j → (b j) k = 0)
      (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      ∀ d k (xs : List H), d ≠ 0 ∨ 2 ≤ xs.length →
        cor d (k + 1) (1 :: xs) = cor d k xs ∧ cor d 0 (1 :: xs) = 0 := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro b degree hb B cor hg d k xs hst
  cases N with
  | zero =>
    have hz (y : H) : y = 0 := b.repr.injective (Subsingleton.elim _ _)
    exact ⟨LinearMap.ext fun y => by rw [hz y, map_zero, map_zero],
      LinearMap.ext fun y => by rw [hz y, map_zero, map_zero]⟩
  | succ L =>
    have read (s : ℕ) (hs : TopologicalSpace.dim W.scheme + 2 ≤ s) (y : H) :
        (cor d (k + 1) (1 :: xs) y).coeff s = (cor d k xs y).coeff s ∧
          (cor d 0 (1 :: xs) y).coeff s = 0 := by
      obtain ⟨V, _, _, _, BV, corV, emb, res, c, _, hV, hemb, _, hsur, hc, _, hC, _, _, hmul, _, _⟩ :=
        geometricBorelStage_divisor_models W L b degree hb B cor hg s (by omega) (by omega)
      have hone : res 1 = 1 := by
        obtain ⟨u, hu⟩ := hsur 1
        have h := hmul 1 u
        rw [one_mul, hu, mul_one] at h
        exact h.symm
      have hst' : emb d ≠ 0 ∨ 2 ≤ (xs.map res).length := by
        rw [List.length_map]
        exact hst.imp_left fun h e => h (hemb (e.trans (map_zero emb).symm))
      have str := ordinaryCor_string V BV corV hV (emb d) k (xs.map res) hst'
      have hm : (1 :: xs).map res = 1 :: xs.map res := by rw [List.map_cons, hone]
      constructor
      · refine mul_left_cancel₀ hc ?_
        rw [← hC, ← hC, hm, str.1]
      · refine (mul_eq_zero.mp ?_).resolve_left hc
        rw [← hC, hm, str.2]
        rfl
    exact ⟨dual_eq_of_stage_coeff _ _ _ fun s hs y => (read s hs y).1,
      dual_eq_of_stage_coeff _ _ _ fun s hs y => (read s hs y).2.trans
        (by rw [LinearMap.zero_apply, Polynomial.coeff_zero])⟩

/-- Both string relations on geometric fundamental-solution covectors with at least
one insertion after the unit, including numerical class zero. -/
theorem geometricBorelString_of_models
    (W : SmoothProjectiveComplexVariety) [ModObj (T).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)] (N : ℕ) :
    let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) H) (degree : Fin N → ℕ)
      (_ : ∀ j k, k ≠ degree j → (b j) k = 0)
      (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses W.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs W B cor →
      (∀ d k x w, cor d (k + 1) (1 :: x :: w) = cor d k (x :: w)) ∧
      (∀ d x w, cor d 0 (1 :: x :: w) = open scoped Classical in
        if d = 0 ∧ w = [] then B x else 0) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  intro b degree hb B cor hg
  have st (d : effectiveNumericalCurveClasses W.structureMap) (x : H) (w : List H)
      (h : ¬ (d = 0 ∧ w = [])) (k : ℕ) :=
    geometricBorelString_stable W N b degree hb B cor hg d k (x :: w) (by
      by_cases hd : d = 0
      · exact Or.inr (Nat.succ_le_succ (List.length_pos_iff.mpr fun e => h ⟨hd, e⟩))
      · exact Or.inl hd)
  constructor
  · intro d k x w
    by_cases h : d = 0 ∧ w = []
    · obtain ⟨rfl, rfl⟩ := h
      exact geometricBorel_cor_string_d_zero_nil W B cor hg k x
    · exact (st d x w h k).1
  · intro d x w
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact geometricBorel_cor_zero_unit_pairing W borelLambda_aeval_punit_injective B cor hg x
    · exact (st d x w h 0).2

end HodgeAtoms
