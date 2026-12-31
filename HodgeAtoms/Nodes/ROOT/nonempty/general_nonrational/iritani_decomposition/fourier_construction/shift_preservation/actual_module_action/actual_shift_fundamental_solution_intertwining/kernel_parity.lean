module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.degree
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bulk_monomial_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W'[" X ", " I "]" => masterEquivariantTarget X I
local notation "F'[" X ", " I "]" => ComplexPoint (W'[X, I]).over
local notation "D'[" X ", " I "]" => effectiveNumericalCurveClasses (W'[X, I]).structureMap
local notation "L'[" X ", " I "]" => LocalizedBorelLoopCohomology F'[X, I] ℂ
local notation "BulkMonomial'[" degree "]" =>
  (({a : {n : ℕ // 0 < n} // Even (degree a)} →₀ ℕ) ×
    Finset {a : {n : ℕ // 0 < n} // Odd (degree a)})

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (degree : {a : ℕ // 0 < a} → ℕ)
  (bulk : letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint (W'[X, I]).over) ℂ)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

/-- The equivariant fundamental solution coefficient commutes with the loop-parity involution
`u ↦ (-1)`-weighted parity up to the sign of the odd part of the bulk monomial: on every
homogeneous class of degree `d`, the coefficient lowers the degree by the Novikov degree (which is
even) plus the first bidegree of the bulk monomial, whose parity equals the parity of the odd-part
cardinality. -/
theorem equivariantFundamentalSolutionCoefficient_parity :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (q : D'[X, I]) (m : BulkMonomial'[degree]) (v : L'[X, I]),
      ((localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ)
          ((equivariantFundamentalSolutionCoefficient W'[X, I]
            (masterTarget_action_coordinates g) degree bulk hbulk q
            (bulkIndexExponent (d := degree) m)).restrictScalars ℂ v) =
        ((-1 : ℤ) ^ m.2.card) •
          ((equivariantFundamentalSolutionCoefficient W'[X, I]
            (masterTarget_action_coordinates g) degree bulk hbulk q
            (bulkIndexExponent (d := degree) m)).restrictScalars ℂ)
            (((localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ) v) := by
  classical
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro q m v
  letI : IsProper (W'[X, I]).over.hom := inferInstance
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim (W'[X, I]).over.left)
    (W'[X, I]).over.hom := inferInstance
  set KM' := (equivariantFundamentalSolutionCoefficient W'[X, I]
    (masterTarget_action_coordinates g) degree bulk hbulk q
    (bulkIndexExponent (d := degree) m)).restrictScalars ℂ
  set PC' := (localizedBorelLoopParity F'[X, I]).toLinearMap.restrictScalars ℂ
  have hparC : ∀ u : L'[X, I], PC' u = localizedBorelLoopParity F'[X, I] u := fun u => rfl
  have hKMC : ∀ u : L'[X, I],
      KM' u = equivariantFundamentalSolutionCoefficient W'[X, I]
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m) u := fun u => rfl
  -- the Novikov degree is even
  have hnov : Even (novikovCurveDegree W'[X, I] q) :=
    _root_.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.actualNovikovGrading_even
      (W'[X, I]).over (TopologicalSpace.dim (W'[X, I]).over.left) q
  set s := (bulkIndexExponent (d := degree) m).sum fun i c => (c : ℤ) * (2 - (degree i : ℤ))
  have hbij : s = (CountableSuperPolynomialAlgebra.monomialBidegree degree m).1 :=
    bulkIndexExponent_sum_degree (d := degree) m
  have hcardz : ((CountableSuperPolynomialAlgebra.monomialBidegree degree m).1 : ZMod 2) =
      (m.2.card : ZMod 2) :=
    CountableSuperPolynomialAlgebra.monomialBidegree_parity degree m
  have hs2 : (s : ZMod 2) = (m.2.card : ZMod 2) := hbij ▸ hcardz
  obtain ⟨k, hk⟩ := hnov
  have hz2 : (IntCast.intCast (s - (m.2.card : ℤ)) : ZMod 2) = 0 := by
    push_cast
    rw [hs2, sub_self]
  have hu : ((2 : ℕ) : ℤ) ∣ (s - (m.2.card : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (s - (m.2.card : ℤ)) 2).mp hz2
  obtain ⟨u, hu⟩ := hu
  have hKadd : ∀ x y : L'[X, I], KM' (x + y) = KM' x + KM' y := fun x y => map_add _ _ _
  have hPadd : ∀ x y : L'[X, I], PC' (x + y) = PC' x + PC' y := fun x y => map_add _ _ _
  have hKsmul : ∀ (a : ℂ) (x : L'[X, I]), KM' (a • x) = a • KM' x := fun a x => map_smul _ _ _
  have hPsmul : ∀ (a : ℂ) (x : L'[X, I]), PC' (a • x) = a • PC' x := fun a x => map_smul _ _ _
  -- the elements satisfying the identity form a complex submodule
  let Tsub : Submodule ℂ (L'[X, I]) :=
    { carrier := {w | PC' (KM' w) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' w)}
      add_mem' := fun {u w} hu hw => by
        have hu' : PC' (KM' u) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' u) := hu
        have hw' : PC' (KM' w) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' w) := hw
        show PC' (KM' (u + w)) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' (u + w))
        rw [hKadd, hPadd, hPadd, hKadd, hu', hw']
        rcases Nat.even_or_odd m.2.card with hP | hP
        · obtain ⟨b, hb⟩ := hP
          have hcard2 : m.2.card = 2 * b := by omega
          rw [hcard2, pow_mul, show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
            one_smul, one_smul, one_smul]
        · obtain ⟨b, hb⟩ := hP
          have hcard2 : m.2.card = 2 * b + 1 := by omega
          rw [hcard2, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
            pow_one, one_mul, neg_one_smul, neg_one_smul, neg_one_smul, neg_add]
      zero_mem' := by
        show PC' (KM' 0) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' 0)
        simp only [map_zero, smul_zero]
      smul_mem' := fun a w hw => by
        have hw' : PC' (KM' w) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' w) := hw
        show PC' (KM' (a • w)) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' (a • w))
        rw [hKsmul, hPsmul, hPsmul, hKsmul, hw']
        rcases Nat.even_or_odd m.2.card with hP | hP
        · obtain ⟨b, hb⟩ := hP
          have hcard2 : m.2.card = 2 * b := by omega
          rw [hcard2, pow_mul, show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
            one_smul, one_smul]
        · obtain ⟨b, hb⟩ := hP
          have hcard2 : m.2.card = 2 * b + 1 := by omega
          rw [hcard2, pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow,
            pow_one, one_mul, neg_one_smul, neg_one_smul, smul_neg] }
  have hdeg : ∀ d : ℤ, localizedBorelLoopDegree F'[X, I] ℂ d ≤ Tsub := fun d w hw => by
    have hKMmem : equivariantFundamentalSolutionCoefficient W'[X, I]
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m) w ∈
        localizedBorelLoopDegree F'[X, I] ℂ
          (d + (-novikovCurveDegree W'[X, I] q - s)) :=
      equivariantFundamentalSolutionCoefficient_mem_degree W'[X, I]
        (masterTarget_action_coordinates g) degree bulk hbulk q
        (bulkIndexExponent (d := degree) m) d w hw
    show PC' (KM' w) = ((-1 : ℤ) ^ m.2.card) • KM' (PC' w)
    rw [hparC, hparC w, hKMC w, hKMC (localizedBorelLoopParity F'[X, I] w)]
    rw [localizedBorelLoopParity_of_mem_degree F'[X, I] _ _ hw,
      localizedBorelLoopParity_of_mem_degree F'[X, I] _ _ hKMmem]
    rcases Int.even_or_odd d with hd | hd <;> rcases Nat.even_or_odd m.2.card with hP | hP
    · obtain ⟨a, ha⟩ := hd
      obtain ⟨b, hb⟩ := hP
      have hcard2 : m.2.card = 2 * b := by omega
      have hT : Even (d + (-novikovCurveDegree W'[X, I] q - s)) :=
        ⟨a - k - b - u, by omega⟩
      rw [if_pos hT, if_pos ⟨a, ha⟩, hcard2, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow, one_smul]
    · obtain ⟨a, ha⟩ := hd
      obtain ⟨b, hb⟩ := hP
      have hcard2 : m.2.card = 2 * b + 1 := by omega
      have hT : ¬Even (d + (-novikovCurveDegree W'[X, I] q - s)) := by
        intro ⟨t, ht⟩
        omega
      rw [if_neg hT, if_pos ⟨a, ha⟩, hcard2, pow_add, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow, pow_one, one_mul, neg_one_smul]
    · obtain ⟨a, ha⟩ := hd
      obtain ⟨b, hb⟩ := hP
      have hcard2 : m.2.card = 2 * b := by omega
      have hT : ¬Even (d + (-novikovCurveDegree W'[X, I] q - s)) := by
        intro ⟨t, ht⟩
        omega
      have hdp : ¬Even d := fun ⟨t, ht⟩ => by omega
      rw [if_neg hT, if_neg hdp, map_neg, hcard2, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow, one_smul]
    · obtain ⟨a, ha⟩ := hd
      obtain ⟨b, hb⟩ := hP
      have hcard2 : m.2.card = 2 * b + 1 := by omega
      have hT : Even (d + (-novikovCurveDegree W'[X, I] q - s)) :=
        ⟨a - k - b - u, by omega⟩
      have hdp : ¬Even d := fun ⟨t, ht⟩ => by omega
      rw [if_pos hT, if_neg hdp, map_neg, hcard2, pow_add, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 from by norm_num, one_pow, pow_one, one_mul, neg_one_smul, neg_neg]
  have htop : ⨆ d : ℤ, localizedBorelLoopDegree F'[X, I] ℂ d = ⊤ :=
    (localizedBorelLoopDegree_isInternal F'[X, I] ℂ).submodule_iSup_eq_top
  have hle : ⨆ d : ℤ, localizedBorelLoopDegree F'[X, I] ℂ d ≤ Tsub := iSup_le hdeg
  rw [htop] at hle
  have hT : Tsub = ⊤ := top_le_iff.mp hle
  have hvT : v ∈ Tsub := by rw [hT]; trivial
  exact hvT

end HodgeAtoms
