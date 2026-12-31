module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_regular
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- In the coordinates of the blowup slice, the Fourier comparison of the reconstruction input
intertwines the divisor direction `ξ` of the quantum connections of the blowup and of the base with the
center branches, in the case where either `z + 1 < 0` or a repeated odd bulk monomial occurs.
`B` and `T` are the `z⁻¹` coefficients of the two fundamental solutions, so that
their derivatives are the matrices of the quantum products. -/
theorem iritaniActualComparison_sliceDivisor_negative
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    -- `z⁻¹` is the variable of the power series: the solution of the blowup has for each power
    -- of `z` a bounded below Laurent support, but no bound uniform in the power.
    let Rpow := 𝒮(p,e,PowerSeries (LaurentSeries ℂ))
    let originPow (a : Rpow) : Rpow := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let coefPow (a : Rpow) d m k (n : ℕ) := (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    ∀ ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2,
    (∀ β, ((ampleCurveEnergy X.structureMap ampleX (mk β) : ℝ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
    let constMatrix (H : Matrix K K ℂ) : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H i j))))
    let cupBase : Matrix K K ℂ := fun
      | .inl a, .inl b => (bX a.1).repr
          (((DirectSum.of _ 2 ξ * DirectSum.of _ b.1 (bX b.1 b.2) :
            OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) a.1) a.2
      | .inr a, .inr b => if a.2.1 = b.2.1 then (bZ a.1).repr
          (((ordinaryCohomologyPullback ℂ (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ 2 ξ) *
            DirectSum.of _ b.1 (bZ b.1 b.2.2) :
            OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)) a.1) a.2.2 else 0
      | _, _ => 0
    let cupBlowup : Matrix K K ℂ := Matrix.of fun i j =>
      bXt.repr (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) (DirectSum.of _ 2 ξ) * bXt j) i
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let f (i : K) : S₀ := coords i - scalar (((coords i).coeff 0).coeff 0)
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    ∀ desc : Matrix K K Rpow, blowSol gen desc →
    ∀ B : Matrix K K R, loopConst B →
      (∀ i j d m k, coef (B i j) d m k 0 = coefPow (desc i j) d m k 1) →
    ∀ T₁ : Matrix K K R, loopConst T₁ →
      (∀ i j d m k, coef (T₁ i j) d m k 0 = coef (M i j) d m k (-1)) →
    ∀ T : Matrix K K R, (∀ i j, IsLoopBulkSubstitution p e f (T₁ i j) (T i j)) →
    let energyD (U V : Matrix K K R) := ∀ i j d m k z,
      coef (V i j) d m k z = (e d : ℂ) * coef (U i j) d m k z
    ∀ B' T' : Matrix K K R, energyD B B' → energyD T T' →
    ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      (z + 1 < 0 ∨ ∃ a : K, Odd (deg a) ∧ 1 < m a) →
      (e d : ℂ) * coef (Ψ i j) d m k z =
        coef ((Ψ * (constMatrix cupBlowup + B') - (constMatrix cupBase + T') * Ψ) i j)
          d m k (z + 1) := by
  classical
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
  intro chow rationalize cl mk
  intro ξ hξ loopConst constMatrix cupBase cupBlowup actual hbasis
  intro coords Ψ M hactual f gen
  intro desc hblow B hloopB hBcoef T₁ hloopT₁ hT₁coef T hsubT energyD B' T' hB' hT'
  intro i j d m k z
  intro hprem
  -- a repeated odd bulk monomial kills every atom on both sides
  by_cases hrep : ∃ a : K, Odd (deg a) ∧ 1 < m a
  · have hcast : ∀ (q : ℕ), Odd (q : ℤ) → ((q : ZMod 2)) = 1 := by
      intro q hq
      obtain ⟨t, ht⟩ := hq
      have ht0 : 0 ≤ t := by omega
      have hq' : q = 2 * t.toNat + 1 := by omega
      subst hq'
      have h2 : (2 : ZMod 2) = 0 := by decide
      push_cast
      rw [h2, zero_mul, zero_add]
    have hm : ¬ TauCeti.OddSquarefree p m := by
      intro hodd
      obtain ⟨a, ha, hma⟩ := hrep
      rcases a with a₁ | a₂
      · have hp : p (Sum.inl a₁ : K) = 1 := hcast a₁.1 ha
        exact absurd (TauCeti.oddSquarefree_iff.mp hodd _ hp) (not_le_of_gt hma)
      · have hp : p (Sum.inr a₂ : K) = 1 := hcast a₂.1 ha
        exact absurd (TauCeti.oddSquarefree_iff.mp hodd _ hp) (not_le_of_gt hma)
    have hzero : ∀ a : R, ((a.coeff d).coeff m) = 0 := fun a =>
      (a.coeff d).coeff_eq_zero_of_not_oddSquarefree hm
    have hcoe0 : ∀ a : R, coef a d m k z = ((((a.coeff d).coeff m).coeff k).coeff z) := fun a => rfl
    have hcoe1 : ∀ a : R, coef a d m k (z + 1) =
        ((((a.coeff d).coeff m).coeff k).coeff (z + 1)) := fun a => rfl
    have hLHS : coef (Ψ i j) d m k z = 0 := by
      rw [hcoe0 (Ψ i j), hzero (Ψ i j)]
      simp
    have hRHS : coef ((Ψ * (constMatrix cupBlowup + B') - (constMatrix cupBase + T') * Ψ) i j)
        d m k (z + 1) = 0 := by
      rw [hcoe1 ((Ψ * (constMatrix cupBlowup + B') - (constMatrix cupBase + T') * Ψ) i j),
        hzero _]
      simp
    rw [hLHS, hRHS, mul_zero]
  · by_cases hz : z + 1 < 0
    · have hzl : z < 0 := by omega
      have hcoe1 : ∀ a : R, coef a d m k (z + 1) =
          ((((a.coeff d).coeff m).coeff k).coeff (z + 1)) := fun a => rfl
      have hLHS : coef (Ψ i j) d m k z = 0 :=
        iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
          frame P one hOne hP bXt hbasis coords Ψ M hactual i j d m k z hzl
      -- coefficient atoms of a finite sum distribute, level by level
      have hsumR : ∀ (x y : R) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
          ((((x + y).coeff d').coeff m').coeff k').coeff z' =
            ((((x.coeff d').coeff m').coeff k').coeff z') +
              ((((y.coeff d').coeff m').coeff k').coeff z') := by
        intro x y d' m' k' z'
        rfl
      have hsubR : ∀ (x y : R) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
          ((((x - y).coeff d').coeff m').coeff k').coeff z' =
            ((((x.coeff d').coeff m').coeff k').coeff z') -
              ((((y.coeff d').coeff m').coeff k').coeff z') := by
        intro x y d' m' k' z'
        rfl
      have hsumF : ∀ {J : Type} [DecidableEq J] (F : J → R) (s : Finset J)
          (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
          ((((∑ l ∈ s, F l).coeff d').coeff m').coeff k').coeff z' =
            ∑ l ∈ s, ((((F l).coeff d').coeff m').coeff k').coeff z' := by
        intro J _ F s d' m' k' z'
        refine Finset.induction ?_ ?_ s
        · simp
        · intro a t hat ih
          simp [Finset.sum_insert hat, hsumR, ih]
      have hSuperMvSum : ∀ {J : Type} [DecidableEq J]
          (F : J → TauCeti.SuperMvPowerSeries p
            (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ)) (LaurentSeries (LaurentPolynomial ℂ))))
          (s : Finset J) (n : K →₀ ℕ),
          (∑ l ∈ s, F l).coeff n = ∑ l ∈ s, (F l).coeff n := by
        intro J _ F s n
        refine Finset.induction ?_ ?_ s
        · simp
        · intro a t hat ih
          simp [Finset.sum_insert hat, TauCeti.SuperMvPowerSeries.coeff_add, ih]
      have hHahnSum : ∀ {J : Type} [DecidableEq J]
          (F : J → HahnSeries ℤ (LaurentPolynomial ℂ)) (s : Finset J) (a : ℤ),
          (∑ l ∈ s, F l).coeff a = ∑ l ∈ s, (F l).coeff a := by
        intro J _ F s a
        refine Finset.induction ?_ ?_ s
        · simp
        · intro a t hat ih
          simp [Finset.sum_insert hat, HahnSeries.coeff_add, ih]
      have hLPSum : ∀ {J : Type} [DecidableEq J]
          (F : J → LaurentPolynomial ℂ) (s : Finset J) (n : ℤ),
          (∑ l ∈ s, F l).coeff n = ∑ l ∈ s, (F l).coeff n := by
        intro J _ F s n
        refine Finset.induction ?_ ?_ s
        · simp
        · intro a t hat ih
          simp [Finset.sum_insert hat, AddMonoidAlgebra.coeff_add, ih]
      -- a nonzero lp-atom of a product decomposes across the factors
      have hLP : ∀ {x y : LaurentPolynomial ℂ} {z' : ℤ}, (x * y).coeff z' ≠ 0 →
          ∃ z₁ z₂ : ℤ, z₁ + z₂ = z' ∧ x.coeff z₁ ≠ 0 ∧ y.coeff z₂ ≠ 0 := by
        intro x y z' h
        rw [AddMonoidAlgebra.coeff_mul] at h
        obtain ⟨m₁, hm₁, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨m₂, hm₂, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
        refine ⟨m₁, m₂, ?_, Finsupp.mem_support_iff.mp hm₁, Finsupp.mem_support_iff.mp hm₂⟩
        by_contra hne
        exact h₂ (ite_eq_right hne)
      have hcoeG : ∀ (a : R) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
          coef a d' m' k' z' = ((((a.coeff d').coeff m').coeff k').coeff z') :=
        fun a d' m' k' z' => rfl
      -- the two comparison matrices only carry z = 0 atoms
      have hB0 : ∀ a b d' m' k' z', z' ≠ 0 →
          ((((B' a b).coeff d').coeff m').coeff k').coeff z' = 0 := by
        intro a b d' m' k' z' h'
        have e1 := hB' a b d' m' k' z'
        rw [hloopB a b d' m' k' z' h', mul_zero] at e1
        exact e1
      have hT0 : ∀ a b d' m' k' z', z' ≠ 0 → coef (T a b) d' m' k' z' = 0 := by
        intro a b d' m' k' z' h'
        obtain ⟨az, bz, hslice, hNS⟩ :=
          (HodgeAtoms.isLoopBulkSubstitution_iff p e f (T₁ a b) (T a b)).mp (hsubT a b) z'
        have haz : ∀ d₀ m₀ k₀, ((az.coeff d₀).coeff m₀).coeff k₀ = 0 := by
          intro d₀ m₀ k₀
          rw [(hslice d₀ m₀ k₀).1]
          exact hloopT₁ a b d₀ m₀ k₀ z' h'
        rw [HodgeAtoms.NovikovSuperSubstitution_def] at hNS
        have hbz : bz = 0 := by
          rw [TauCeti.NovikovSeries.ext_iff]
          intro d₀
          rw [TauCeti.SuperMvPowerSeries.ext_iff]
          funext m₀
          show (bz.coeff d₀).coeff m₀ = 0
          obtain ⟨hfin, hsum⟩ := hNS d₀ m₀
          rw [hsum]
          have hterm : ∀ t : DX × (K →₀ ℕ), (az.coeff t.1).coeff t.2 = 0 := by
            intro t
            ext k₀
            simpa using haz t.1 t.2 k₀
          refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
          simp [hterm t]
        calc coef (T a b) d' m' k' z'
            = (((bz.coeff d').coeff m').coeff k' : ℂ) := ((hslice d' m' k').2).symm
          _ = 0 := by rw [hbz]; simp
      have hT'0 : ∀ a b d' m' k' z', z' ≠ 0 →
          ((((T' a b).coeff d').coeff m').coeff k').coeff z' = 0 := by
        intro a b d' m' k' z' h'
        have h1 := hT' a b d' m' k' z'
        rw [hT0 a b d' m' k' z' h', mul_zero] at h1
        exact h1
      have hConst0 : ∀ (H : Matrix K K ℂ) (a b : K) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
          z' ≠ 0 →
          ((((constMatrix H a b).coeff d').coeff m').coeff k').coeff z' = 0 := by
        intro H a b d' m' k' z' h'
        rw [show (constMatrix H) a b = TauCeti.NovikovSeries.single 0
            (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H a b)))) from rfl]
        show (((((TauCeti.NovikovSeries.single (0 : DX)
            (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H a b))))).coeff d').coeff
              m').coeff k').coeff z') = 0
        by_cases h0 : d' = 0
        · subst h0
          rw [TauCeti.NovikovSeries.coeff_single_same]
          by_cases h1 : m' = 0
          · subst h1
            rw [TauCeti.SuperMvPowerSeries.coeff_zero_C]
            by_cases h2 : k' = 0
            · subst h2
              rw [HahnSeries.C_apply, HahnSeries.coeff_single_same,
                LaurentPolynomial.C_apply, if_neg h']
            · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h2]
              simp
          · rw [TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero h1]
            simp
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne h0]
          simp
      have hP1 : ∀ a b d' m' k' z', z' ≠ 0 → coef ((constMatrix cupBlowup + B') a b) d' m' k' z' = 0 := by
        intro a b d' m' k' z' h'
        have e := hsumR (constMatrix cupBlowup a b) (B' a b) d' m' k' z'
        rw [hConst0 cupBlowup a b d' m' k' z' h', hB0 a b d' m' k' z' h', add_zero] at e
        exact e
      have hP2 : ∀ a b d' m' k' z', z' ≠ 0 → coef ((constMatrix cupBase + T') a b) d' m' k' z' = 0 := by
        intro a b d' m' k' z' h'
        have e := hsumR (constMatrix cupBase a b) (T' a b) d' m' k' z'
        rw [hConst0 cupBase a b d' m' k' z' h', hT'0 a b d' m' k' z' h', add_zero] at e
        exact e
      -- a nonzero atom of a product decomposes across all four levels
      have atomNe : ∀ (P Q : R) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
          ((((P * Q).coeff d').coeff m').coeff k').coeff z' ≠ 0 →
          ∃ (d₁ d₂ : DX) (m₁ m₂ : K →₀ ℕ) (k₁ k₂ : ℤ) (z₁ z₂ : ℤ),
            d₁ + d₂ = d' ∧ m₁ + m₂ = m' ∧ k₁ + k₂ = k' ∧ z₁ + z₂ = z' ∧
            ((((P.coeff d₁).coeff m₁).coeff k₁).coeff z₁ ≠ 0) ∧
            ((((Q.coeff d₂).coeff m₂).coeff k₂).coeff z₂ ≠ 0) := by
        intro P Q d' m' k' z' h
        have hn : TauCeti.OddSquarefree p m' := by
          by_contra hn'
          exact h (by
            rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree
              ((P * Q).coeff d') hn']
            simp)
        -- Novikov level: the product is the convolution over a finite set of support pairs
        have hfinS := TauCeti.NovikovSeries.finite_setOf_add_eq P Q d'
        have hs : (P * Q).coeff d' =
            ∑ p ∈ hfinS.toFinset, P.coeff p.1 * Q.coeff p.2 :=
          TauCeti.NovikovSeries.coeff_mul_eq_sum (s := hfinS.toFinset)
            (fun p hp => (Set.Finite.mem_toFinset hfinS).mp hp |>.1)
            (fun u v huv hu hv =>
              (Set.Finite.mem_toFinset hfinS).mpr ⟨huv, hu, hv⟩)
        rw [hs] at h
        -- distribute atoms over the surviving sums
        rw [hSuperMvSum (J := DX × DX) (fun p => P.coeff p.1 * Q.coeff p.2)
          hfinS.toFinset m'] at h
        rw [hHahnSum] at h
        rw [hLPSum] at h
        obtain ⟨q, hqS, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        obtain ⟨hqq, -, -⟩ := (Set.Finite.mem_toFinset hfinS).mp hqS
        -- SuperMv level at m'
        rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ hn] at hq
        rw [hHahnSum] at hq
        rw [hLPSum] at hq
        obtain ⟨u, huAnt, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        have hpm : u.1 + u.2 = m' := by simpa using huAnt
        rw [HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul] at hu
        have hV : (((P.coeff q.1).coeff u.1 *
            ((AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
              (LaurentSeries (LaurentPolynomial ℂ))) ^ TauCeti.oddDegree p u.1)
              ((Q.coeff q.2).coeff u.2)).coeff k').coeff z' ≠ 0 :=
          (smul_ne_zero_iff_ne _).mp hu
        -- the twist is the identity, so it drops out
        have hid : (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ))) ^ TauCeti.oddDegree p u.1 =
              1 := one_pow _
        have h1 : ∀ y : LaurentSeries (LaurentPolynomial ℂ),
            ((1 : LaurentSeries (LaurentPolynomial ℂ) →ₐ[LaurentSeries (LaurentPolynomial ℂ)]
              LaurentSeries (LaurentPolynomial ℂ)) y) = y := fun _ => rfl
        rw [hid, h1] at hV
        -- HahnSeries level at k'
        rw [HahnSeries.coeff_mul] at hV
        rw [hLPSum] at hV
        obtain ⟨ij, hijAnt, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV
        have hkk : ij.1 + ij.2 = k' := by
          have h := hijAnt
          rw [Finset.mem_antidiagonal] at h
          exact h.2.2
        obtain ⟨z₁, z₂, hzz, hx₁, hy₂⟩ := hLP hij
        exact ⟨q.1, q.2, u.1, u.2, ij.1, ij.2, z₁, z₂, hqq, hpm, hkk, hzz, hx₁, hy₂⟩
      have vanL : coef ((Ψ * (constMatrix cupBlowup + B')) i j) d m k (z + 1) = 0 := by
        by_contra hne
        rw [hcoe1 ((Ψ * (constMatrix cupBlowup + B')) i j), Matrix.mul_apply] at hne
        have hsumEq := hsumF (J := K) (fun l => Ψ i l * (constMatrix cupBlowup + B') l j)
          Finset.univ d m k (z + 1)
        rw [hsumEq] at hne
        obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨d₁, d₂, m₁, m₂, k₁, k₂, z₁, z₂, -, -, -, hzz, hx, hy⟩ :=
          atomNe (Ψ i l) ((constMatrix cupBlowup + B') l j) d m k (z + 1) hl
        by_cases hz2 : z₂ = 0
        · subst hz2
          have h0 := iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ
            hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual i l d₁ m₁ k₁ z₁
            (by omega : z₁ < 0)
          exact hx h0
        · exact absurd (hP1 l j d₂ m₂ k₂ z₂ hz2) hy
      have van2 : coef (((constMatrix cupBase + T') * Ψ) i j) d m k (z + 1) = 0 := by
        by_contra hne
        rw [hcoe1 (((constMatrix cupBase + T') * Ψ) i j), Matrix.mul_apply] at hne
        have hsumEq := hsumF (J := K) (fun l => (constMatrix cupBase + T') i l * Ψ l j)
          Finset.univ d m k (z + 1)
        rw [hsumEq] at hne
        obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨d₁, d₂, m₁, m₂, k₁, k₂, z₁, z₂, -, -, -, hzz, hx, hy⟩ :=
          atomNe ((constMatrix cupBase + T') i l) (Ψ l j) d m k (z + 1) hl
        by_cases hz1 : z₁ = 0
        · subst hz1
          have h0 := iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ
            hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual l j d₂ m₂ k₂ z₂
            (by omega : z₂ < 0)
          exact hy h0
        · exact absurd (hP2 i l d₁ m₁ k₁ z₁ hz1) hx
      have hsubE : coef (((Ψ * (constMatrix cupBlowup + B') - (constMatrix cupBase + T') * Ψ) i j))
            d m k (z + 1)
          = coef (((Ψ * (constMatrix cupBlowup + B')) i j)) d m k (z + 1)
            - coef (((constMatrix cupBase + T') * Ψ) i j) d m k (z + 1) := by
        rw [hcoe1 ((Ψ * (constMatrix cupBlowup + B') - (constMatrix cupBase + T') * Ψ) i j),
          hcoe1 ((Ψ * (constMatrix cupBlowup + B')) i j),
          hcoe1 (((constMatrix cupBase + T') * Ψ) i j),
          Matrix.sub_apply, hsubR]
      rw [hLHS, mul_zero, hsubE, vanL, van2, sub_self]
    · exfalso
      rcases hprem with hlt | hodd
      · exact hz hlt
      · exact hrep hodd

end HodgeAtoms
