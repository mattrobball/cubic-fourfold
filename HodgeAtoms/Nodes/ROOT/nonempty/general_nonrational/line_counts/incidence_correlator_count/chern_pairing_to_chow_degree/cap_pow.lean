module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additiveChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering


public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory AlgebraicTopology
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ChernPairing

/-- On a smooth projective integral complex variety `W` of pure dimension `m`, pairing
`c₁(N)^d ∪ β` with the cycle class of `γ` equals pairing `β` with the cycle class of
`c₁(N)^d ∩ γ`, for every line bundle `N` and every rational class `β`. -/
@[blueprint "incidence_correlator_count_kronecker_chern_cap_pow"]
lemma kronecker_cup_chernCapPow (W : Over (Spec (CommRingCat.of ℂ))) (m : ℕ)
    [Smooth W.hom] [SmoothOfRelativeDimension m W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ))]
    (hSepW : W.left.IsSeparated) :
    ∀ (N : InvertibleSheaf W.left) (d k : ℕ)
      (β : (TopCat.of (ComplexPoint W)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k))
      (γ : ChowGroup W.left ((k + d : ℕ) : ℤ)),
      have := N.property
      ((TopCat.of (ComplexPoint W)).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ
        (2 * (k + d))
        ((TopCat.of (ComplexPoint W)).singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * d) (2 * k) (2 * (k + d)) (by omega)
          ((singularCohomologyCupPower (TopCat.of (ComplexPoint W)) (rationalAlgebraicLineBundleFirstChernClass W hSepW N)).1 d) β)).hom
        (projectiveCycleClass W ((k + d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
      ((TopCat.of (ComplexPoint W)).singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * k) β).hom
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (ChernOperators.chernCapPow ℂ N.obj d (k : ℤ)
            (Eq.mp (congrArg (ChowGroup W.left)
              (show ((k + d : ℕ) : ℤ) = (k : ℤ) + (d : ℤ) by omega)) γ)))) := by
  let TW : TopCat := TopCat.of (ComplexPoint W)
  let c1Q (N : InvertibleSheaf W.left) :
      TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    rationalAlgebraicLineBundleFirstChernClass W hSepW N
  show ∀ (N : InvertibleSheaf W.left) (d k : ℕ)
      (β : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k))
      (γ : ChowGroup W.left ((k + d : ℕ) : ℤ)),
      have := N.property
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ
        (2 * (k + d))
        (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * d) (2 * k) (2 * (k + d)) (by omega)
          ((singularCohomologyCupPower TW (c1Q N)).1 d) β)).hom
        (projectiveCycleClass W ((k + d : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * k) β).hom
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (ChernOperators.chernCapPow ℂ N.obj d (k : ℤ)
            (Eq.mp (congrArg (ChowGroup W.left)
              (show ((k + d : ℕ) : ℤ) = (k : ℤ) + (d : ℤ) by omega)) γ))))
  have hCapStep : ∀ (N : InvertibleSheaf W.left) (k : ℕ)
      (β : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * k))
      (γ : ChowGroup W.left ((k + 1 : ℕ) : ℤ)),
      have := N.property
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ
        (2 * (k + 1))
        (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 (2 * k) (2 * (k + 1)) (by omega)
          (c1Q N) β)).hom
        (projectiveCycleClass W ((k + 1 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * k) β).hom
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ]
          (HodgeAtoms.Chow.ChowGroup.chernCap ℂ N.obj (n := (k : ℤ))
            (Eq.mp (congrArg (ChowGroup W.left)
              (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega)) γ)))) := by
    intro N k β γ
    have := N.property
    have hK := TopCat.singularCap_comp_singularKronecker TW ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
      2 (2 * k) (2 * (k + 1)) (by omega) (c1Q N) β
    rw [← LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hK)
      (projectiveCycleClass W ((k + 1 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ))]
    change (TW.singularKronecker ℚ (2 * k) β).hom
      ((TW.singularCap ℚ (λ_ _).inv (λ_ _).hom 2 (2 * k) (2 * (k + 1)) (by omega) (c1Q N)).hom
        (projectiveCycleClass W ((k + 1 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ))) = _
    have hc1 : c1Q N = (integralCoefficientMap TW 2).hom
        ((cochainModelComparison ℤ TW 2).hom (algebraicLineBundleFirstChernClass W m N)) :=
      rationalFirstChern_eq_of_constantDimension W m hSepW N
    rw [hc1, ← chern_cap_cycle_class W m N k ((1 : ℚ) ⊗ₜ[ℤ] γ)]
    congr 2
    have hCast : cast (congrArg (fun t => ℚ ⊗[ℤ] ChowGroup W.left t)
        (show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega))
        ((TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
          ((ChernOperators.chernOperator ℂ W.left
            ((InvertibleSheaf.toFixedRankOne W.left).obj N) 1
            ((k + 1 : ℕ) : ℤ)).toIntLinearMap)) ((1 : ℚ) ⊗ₜ[ℤ] γ)) =
        (1 : ℚ) ⊗ₜ[ℤ]
          (Eq.mp (congrArg (ChowGroup W.left)
            (show ((k : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (k : ℤ) by omega))
            (ChernOperators.chernOperator ℂ W.left
              ((InvertibleSheaf.toFixedRankOne W.left).obj N) 1 ((k : ℤ) + 1)
              (Eq.mp (congrArg (ChowGroup W.left)
                (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega)) γ))) := by
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap]
      have hgen : ∀ (a b : ℤ) (h : a = b) (x : ChowGroup W.left a),
          cast (congrArg (fun t => ℚ ⊗[ℤ] ChowGroup W.left t) h) ((1 : ℚ) ⊗ₜ[ℤ] x) =
            (1 : ℚ) ⊗ₜ[ℤ] Eq.mp (congrArg (ChowGroup W.left) h) x := by
        rintro a _ rfl x; rfl
      have hBridge : ∀ (a b : ℤ) (hab : a = b)
          (ha : a - ((1 : ℕ) : ℤ) = (k : ℤ))
          (hb : b - ((1 : ℕ) : ℤ) = (k : ℤ))
          (w : ChowGroup W.left a),
          Eq.mp (congrArg (ChowGroup W.left) ha)
            (ChernOperators.chernOperator ℂ W.left
              ((InvertibleSheaf.toFixedRankOne W.left).obj N) 1 a w) =
          Eq.mp (congrArg (ChowGroup W.left) hb)
            (ChernOperators.chernOperator ℂ W.left
              ((InvertibleSheaf.toFixedRankOne W.left).obj N) 1 b
              (Eq.mp (congrArg (ChowGroup W.left) hab) w)) := by
        rintro a _ rfl _ _ w; rfl
      exact (hgen _ _ (by omega) _).trans
        (congrArg (fun u => (1 : ℚ) ⊗ₜ[ℤ] u)
          (hBridge _ _ (by omega) (by omega) (by omega) γ))
    rw [hCast, incidence_correlator_count_chern_operator_one ℂ W.left N (k : ℤ)
      (Eq.mp (congrArg (ChowGroup W.left)
        (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega)) γ)]
  intro N d
  induction d with
  | zero =>
    intro k β γ
    have := N.property
    rw [(singularCohomologyCupPower TW (c1Q N)).2.1]
    erw [← TopCat.singularCohomologyZeroOne_def (k := ℚ) TW]
    have hUnit : TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * 0) (2 * k) (2 * (k + 0)) (by omega)
        (TW.singularCohomologyZeroOne (k := ℚ)) β = β :=
      TW.singularCup_singularCohomologyZeroOne_left (by omega) β
    rw [hUnit]
    let γ₀ : ChowGroup W.left ((k : ℤ) + (0 : ℕ)) :=
      Eq.mp (congrArg (ChowGroup W.left)
        (show ((k + 0 : ℕ) : ℤ) = (k : ℤ) + (0 : ℕ) by omega)) γ
    have hCapZero : ChernOperators.chernCapPow ℂ N.obj 0 (k : ℤ) γ₀ = γ :=
      (ChernOperators.chernCapPow_zero_apply ℂ N.obj (k : ℤ) γ₀).trans (by simp [γ₀])
    exact congrArg (fun cycle : ChowGroup W.left (k : ℤ) =>
      (TW.singularKronecker ℚ (2 * k) β).hom
        (projectiveCycleClass W (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] cycle))) hCapZero.symm
  | succ d ih =>
    intro k β γ
    have := N.property
    -- Rewrite `(c1Q N)^(d+1) ∪ β = (c1Q N) ∪ ((c1Q N)^d ∪ β)` via associativity in
    -- `singularCohomologyCupAlgebra` (wait: `u^(d+1) = u * u^d` in the ring since `u^d * u = u * u^d`!).
    have hCupStep :
        TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (d + 1)) (2 * k) (2 * (k + (d + 1))) (by omega)
          ((singularCohomologyCupPower TW (c1Q N)).1 (d + 1)) β =
        TW.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 (2 * (k + d)) (2 * (k + (d + 1))) (by omega)
          (c1Q N)
          (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * d) (2 * k) (2 * (k + d)) (by omega)
            ((singularCohomologyCupPower TW (c1Q N)).1 d) β) := by
      -- Compare in `DirectSum ℕ HQ` using `singularCohomologyCupAlgebra`!
      let HQ : ℕ → Type := fun n =>
        TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n
      apply DirectSum.of_injective (β := HQ) (2 * (k + (d + 1)))
      have hAlg := (singularCohomologyCupAlgebra TW ℚ).1
      have hPow := (singularCohomologyCupPower TW (c1Q N)).2.2.2.1
      have hMul1 : ∀ (p q n : ℕ) (h : p + q = n) (u : HQ p) (v : HQ q),
          DirectSum.of HQ n (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom p q n h u v) =
            DirectSum.of HQ p u * DirectSum.of HQ q v := by
        rintro p q _ rfl u v
        exact (hAlg p q u v).symm
      rw [hMul1, hMul1, hMul1, hPow (d + 1), hPow d, pow_succ', mul_assoc]
    rw [hCupStep]
    refine (hCapStep N (k + d) _ γ).trans ?_
    rw [ih k β _, ChernOperators.chernCapPow_succ_apply]
    congr 3


/-- On a smooth projective integral complex variety `W` with line bundles `L₁, L₂`, and `a + b = 4`:
pairing `c₁(L₁)^(5-a) ∪ c₁(L₂)^(5-b)` with the cycle class of a 6-cycle `α` equals pairing the unit
class with the class of the zero-cycle `c₁(L₁)^(5-a) ∩ c₁(L₂)^(5-b) ∩ α`. -/
lemma kronecker_two_chernCapPows (W : Over (Spec (CommRingCat.of ℂ))) (m : ℕ)
    [Smooth W.hom] [SmoothOfRelativeDimension m W.hom] [LocallyOfFiniteType W.hom]
    [QuasiCompact W.hom] [T2Space (ComplexPoint W)] [SecondCountableTopology (ComplexPoint W)]
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    [LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ))]
    (hSepW : W.left.IsSeparated) (a b : ℕ) (hab : a + b = 4) (L1 L2 : InvertibleSheaf W.left)
    (α : ChowGroup W.left 6) :
    let TW : TopCat := TopCat.of (ComplexPoint W)
    let c1Q (N : InvertibleSheaf W.left) :
        TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      rationalAlgebraicLineBundleFirstChernClass W hSepW N
    let H1Qpow := (singularCohomologyCupPower TW (c1Q L1)).1 (5 - a)
    let H2Qpow := (singularCohomologyCupPower TW (c1Q L2)).1 (5 - b)
    let cup12Q : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 12 :=
      TW.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
        (2 * (5 - a)) (2 * (5 - b)) 12 (by omega) H1Qpow H2Qpow
    haveI := L1.property
    haveI := L2.property
    let z0 : ChowGroup W.left 0 :=
      ChernOperators.chernCapPow ℂ L1.obj (5 - a) 0
        (Eq.mp (congrArg (ChowGroup W.left) (by omega : (5 - a : ℤ) = 0 + ((5 - a : ℕ) : ℤ)))
          (ChernOperators.chernCapPow ℂ L2.obj (5 - b) (5 - a : ℤ)
            (Eq.mp (congrArg (ChowGroup W.left) (by omega : (6 : ℤ) = (5 - a : ℤ) + ((5 - b : ℕ) : ℤ)))
              α)))
    (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 12 cup12Q).hom
      (projectiveCycleClass W 6 ((1 : ℚ) ⊗ₜ[ℤ] α)) =
    (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
      (TW.singularCohomologyZeroOne (k := ℚ))).hom
      (projectiveCycleClass W 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := by
  intro TW c1Q H1Qpow H2Qpow cup12Q z0
  have hCapPow := kronecker_cup_chernCapPow W m hSepW
  have hComm12 : cup12Q =
      TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - b)) (2 * (5 - a)) 12 (by omega)
        H2Qpow
        (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - a)) (2 * 0) (2 * (5 - a)) (by omega)
          H1Qpow (TW.singularCohomologyZeroOne (k := ℚ))) := by
    rw [TW.singularCup_singularCohomologyZeroOne_right (by omega) H1Qpow]
    have hgc := TopCat.singularCup_gradedComm_tensorUnit TW ℚ
      (μ := (λ_ (ModuleCat.of ℚ ℚ)).hom)
      (by rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id, Category.id_comp])
      (show 2 * (5 - a) + 2 * (5 - b) = 12 by omega) H1Qpow H2Qpow
    have hSign : ((-1 : ℤ) ^ ((2 * (5 - a)) * (2 * (5 - b)))) = 1 := by
      rw [show (2 * (5 - a)) * (2 * (5 - b)) = 2 * ((5 - a) * (2 * (5 - b))) by ring,
        pow_mul, neg_one_sq, one_pow]
    rw [hSign, one_zsmul] at hgc
    exact hgc.symm
  -- Now apply `hCapPow L2` (from `6` down to `5 - a`) then `hCapPow L1` (from `5 - a` down to `0`)!
  have hFinalQ :
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 12 cup12Q).hom
        (projectiveCycleClass W 6 ((1 : ℚ) ⊗ₜ[ℤ] α)) =
      (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (TW.singularCohomologyZeroOne (k := ℚ))).hom
        (projectiveCycleClass W 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := by
    have hTrans : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
        (u₁ : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * m₁))
        (u₂ : TW.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * m₂))
        (γ₁ : ChowGroup W.left (m₁ : ℤ)) (γ₂ : ChowGroup W.left (m₂ : ℤ)),
        HEq u₁ u₂ → HEq γ₁ γ₂ →
        (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * m₁) u₁).hom
          (projectiveCycleClass W (m₁ : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ₁)) =
        (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * m₂) u₂).hom
          (projectiveCycleClass W (m₂ : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] γ₂)) := by
      rintro m _ rfl u₁ u₂ γ₁ γ₂ hu hγ
      rw [eq_of_heq hu, eq_of_heq hγ]
    have hMpHEq : ∀ {x y : ℤ} (h : x = y) (v : ChowGroup W.left x),
        HEq v (Eq.mp (congrArg (ChowGroup W.left) h) v) := by
      rintro x _ rfl v; rfl
    have hm6 : (6 : ℕ) = (5 - a) + (5 - b) := by omega
    have h6' : (6 : ℤ) = (((5 - a) + (5 - b) : ℕ) : ℤ) := by omega
    let β1 := TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - a)) (2 * 0) (2 * (5 - a)) (by omega)
      H1Qpow (TW.singularCohomologyZeroOne (k := ℚ))
    have hStepL2 := hCapPow L2 (5 - b) (5 - a) β1 (Eq.mp (congrArg (ChowGroup W.left) h6') α)
    let γMid : ChowGroup W.left ((0 + (5 - a) : ℕ) : ℤ) :=
      Eq.mp (congrArg (ChowGroup W.left) (show (5 - a : ℤ) = ((0 + (5 - a) : ℕ) : ℤ) by omega))
        (ChernOperators.chernCapPow ℂ L2.obj (5 - b) (5 - a : ℤ)
          (Eq.mp (congrArg (ChowGroup W.left)
            (show (6 : ℤ) = (5 - a : ℤ) + ((5 - b : ℕ) : ℤ) by omega)) α))
    have hStepL1 := hCapPow L1 (5 - a) 0 (TW.singularCohomologyZeroOne (k := ℚ)) γMid
    have h1 : (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 12 cup12Q).hom
          (projectiveCycleClass W 6 ((1 : ℚ) ⊗ₜ[ℤ] α)) =
        (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ
          (2 * ((5 - a) + (5 - b)))
          (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - b)) (2 * (5 - a))
            (2 * ((5 - a) + (5 - b))) (by omega) H2Qpow β1)).hom
          (projectiveCycleClass W (((5 - a) + (5 - b) : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] Eq.mp (congrArg (ChowGroup W.left) h6') α)) := by
      refine hTrans hm6 cup12Q _ α _ ?_ (hMpHEq h6' α)
      rw [hComm12]
      have hCupHEq : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : 2 * (5 - b) + 2 * (5 - a) = n₁)
          (h2 : 2 * (5 - b) + 2 * (5 - a) = n₂),
          HEq (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - b)) (2 * (5 - a)) n₁ h1 H2Qpow β1)
              (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - b)) (2 * (5 - a)) n₂ h2 H2Qpow β1) := by
        rintro n _ rfl _ _; rfl
      exact hCupHEq (by omega) _ _
    have h2 : (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ (2 * (5 - a)) β1).hom
          (projectiveCycleClass W ((5 - a : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ]
              ChernOperators.chernCapPow ℂ L2.obj (5 - b) ((5 - a : ℕ) : ℤ)
                (Eq.mp (congrArg (ChowGroup W.left) (by omega))
                  (Eq.mp (congrArg (ChowGroup W.left) h6') α)))) =
        (TW.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ
          (2 * (0 + (5 - a)))
          (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - a)) (2 * 0) (2 * (0 + (5 - a))) (by omega)
            H1Qpow (TW.singularCohomologyZeroOne (k := ℚ)))).hom
          (projectiveCycleClass W ((0 + (5 - a) : ℕ) : ℤ)
            ((1 : ℚ) ⊗ₜ[ℤ] γMid)) := by
      refine hTrans (by omega : (5 - a) = 0 + (5 - a)) β1 _ _ _ ?_ ?_
      · have hCupHEq : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (h1 : 2 * (5 - a) + 2 * 0 = n₁)
            (h2 : 2 * (5 - a) + 2 * 0 = n₂),
            HEq (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - a)) (2 * 0) n₁ h1
                  H1Qpow (TW.singularCohomologyZeroOne (k := ℚ)))
                (TW.singularCup ℚ (λ_ _).inv (λ_ _).hom (2 * (5 - a)) (2 * 0) n₂ h2
                  H1Qpow (TW.singularCohomologyZeroOne (k := ℚ))) := by
          rintro n _ rfl _ _; rfl
        exact hCupHEq (by omega) _ _
      · have hMpComp : ∀ {x y z : ℤ} (hxy : x = y) (hyz : y = z) (hxz : x = z) (v : ChowGroup W.left x),
            Eq.mp (congrArg (ChowGroup W.left) hyz) (Eq.mp (congrArg (ChowGroup W.left) hxy) v) =
              Eq.mp (congrArg (ChowGroup W.left) hxz) v := by
          rintro x _ _ rfl rfl _ v; rfl
        have hEqInt : ((5 - a : ℕ) : ℤ) = (5 - a : ℤ) := by omega
        have h1' := hMpComp h6' (by omega) (by omega : (6 : ℤ) = ((5 - a : ℕ) : ℤ) + ((5 - b : ℕ) : ℤ)) α
        rw [h1']
        have hgen : ∀ (k₁ k₂ : ℤ) (hk : k₁ = k₂)
            (h1 : (6 : ℤ) = k₁ + ((5 - b : ℕ) : ℤ)) (h2 : (6 : ℤ) = k₂ + ((5 - b : ℕ) : ℤ)),
            HEq (ChernOperators.chernCapPow ℂ L2.obj (5 - b) k₁ (Eq.mp (congrArg (ChowGroup W.left) h1) α))
                (ChernOperators.chernCapPow ℂ L2.obj (5 - b) k₂ (Eq.mp (congrArg (ChowGroup W.left) h2) α)) := by
          rintro k _ rfl _ _; rfl
        exact (hgen ((5 - a : ℕ) : ℤ) (5 - a : ℤ) hEqInt (by omega) (by omega)).trans
          (hMpHEq (show (5 - a : ℤ) = ((0 + (5 - a) : ℕ) : ℤ) by omega) _)
    have hEnd : ChernOperators.chernCapPow ℂ L1.obj (5 - a) ((0 : ℕ) : ℤ)
          (Eq.mp (congrArg (ChowGroup W.left) (show ((0 + (5 - a) : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + ((5 - a : ℕ) : ℤ) by omega)) γMid) =
        z0 := by
      dsimp only [z0, γMid]
      congr 1
    exact h1.trans (hStepL2.trans (h2.trans (hStepL1.trans (by rw [hEnd]; rfl))))
  exact hFinalQ

end ChernPairing

end HodgeAtoms

end
