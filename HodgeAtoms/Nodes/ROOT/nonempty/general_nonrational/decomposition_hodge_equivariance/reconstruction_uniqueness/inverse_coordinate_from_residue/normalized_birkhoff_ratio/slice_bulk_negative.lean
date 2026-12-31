module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_regular
import TauCeti.Algebra.Polynomial.Laurent.Coeff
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
intertwines every bulk direction of the quantum connections of the blowup and of the base with the
center branches. `B` and `T` are the `z⁻¹` coefficients of the two fundamental solutions. The
derivatives are right derivatives; `(∂T) Ψ` with its sign is written `∂(T Ψ) - T ∂Ψ`. This is the
negative loop degree branch, where `z + 1 < 0` forces both sides to vanish. -/
theorem iritaniActualComparison_sliceBulk_negative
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
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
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
    ∀ a : K,
    let bulkD (U V : Matrix K K R) := ∀ i j d,
      (V i j).coeff d = TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a ((U i j).coeff d)
    ∀ Ψ' B' G : Matrix K K R, bulkD Ψ Ψ' → bulkD B B' → bulkD (T * Ψ) G →
    ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z + 1 < 0 →
      coef (Ψ' i j) d m k z = coef ((Ψ * B' - (G - T * Ψ')) i j) d m k (z + 1) := by
  classical
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
  intro loopConst actual hbasis
  intro coords Ψ M hactual f gen
  intro desc hblow B hloopB hBcoef T₁ hloopT₁ hT₁coef T hsubT a bulkD
  intro Ψ' B' G hΨ' hB' hG
  intro i j d m k z hz
  have hcoef : ∀ (a0 : R) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
      coef a0 d' m' k' z' = ((((a0.coeff d').coeff m').coeff k').coeff z') :=
    fun _ _ _ _ _ => rfl
  -- Nonnegative loop support of Ψ
  have hΨn : ∀ a0 b0 d' m' k' z', z' < 0 → coef (Ψ a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' hz'
    exact iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ
      hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual a0 b0 d' m' k' z' hz'
  -- T is supported at loop degree zero
  have hT0 : ∀ a0 b0 d' m' k' z', z' ≠ 0 → coef (T a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' h'
    obtain ⟨az, bz, hslice, hNS⟩ :=
      (HodgeAtoms.isLoopBulkSubstitution_iff p e f (T₁ a0 b0) (T a0 b0)).mp (hsubT a0 b0) z'
    have haz : ∀ d₀ m₀ k₀, ((az.coeff d₀).coeff m₀).coeff k₀ = 0 := by
      intro d₀ m₀ k₀
      rw [(hslice d₀ m₀ k₀).1]
      exact hloopT₁ a0 b0 d₀ m₀ k₀ z' h'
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
    calc coef (T a0 b0) d' m' k' z'
        = (((bz.coeff d').coeff m').coeff k' : ℂ) := ((hslice d' m' k').2).symm
      _ = 0 := by rw [hbz]; simp
  have hTn : ∀ a0 b0 d' m' k' z', z' < 0 → coef (T a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' hz'
    exact hT0 a0 b0 d' m' k' z' (by omega)
  have hBn : ∀ a0 b0 d' m' k' z', z' < 0 → coef (B a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' hz'
    exact hloopB a0 b0 d' m' k' z' (by omega)
  -- Bulk derivative preserves nonnegative loop support
  have hPDzero : ∀ (U : R) (d' : DX) (m' : K →₀ ℕ) (k' z' : ℤ),
      (∀ m0 k0 z0, z0 < 0 → (((U.coeff d').coeff m0).coeff k0).coeff z0 = 0) →
      z' < 0 →
      (((TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id _ _) a (U.coeff d')).coeff m').coeff k').coeff z' = 0 := by
    intro U d' m' k' z' hU hz'
    rw [TauCeti.SuperMvPowerSeries.coeff_pderiv]
    have hconst : (m' a : LaurentSeries (LaurentPolynomial ℂ)) + 1 =
        HahnSeries.single (0 : ℤ) ((m' a : LaurentPolynomial ℂ) + 1) := by
      apply HahnSeries.ext
      funext k0
      by_cases hk0 : k0 = 0
      · subst hk0
        simp [HahnSeries.coeff_add]
        rw [← HahnSeries.single_zero_natCast (Γ := ℤ) (R := LaurentPolynomial ℂ) (n := m' a)]
        exact HahnSeries.coeff_single_same (0 : ℤ) (m' a : LaurentPolynomial ℂ)
      · simp [HahnSeries.coeff_add, hk0]
        rw [← HahnSeries.single_zero_natCast (Γ := ℤ) (R := LaurentPolynomial ℂ) (n := m' a)]
        exact HahnSeries.coeff_single_of_ne hk0
    rw [hconst, HahnSeries.coeff_single_zero_mul]
    have hneg_smul : ∀ y : LaurentSeries (LaurentPolynomial ℂ),
        (-1 : ℤˣ) • y = -y := by
      intro y
      simp
    have hu_zero : ∀ (u : ℤˣ) (y : LaurentSeries (LaurentPolynomial ℂ)) (k0 z0 : ℤ),
        ((y.coeff k0).coeff z0 = 0) → (((u • y).coeff k0).coeff z0) = 0 := by
      intro u y k0 z0 hy
      rcases Int.units_eq_one_or u with rfl | h
      · simpa using hy
      · rw [h, hneg_smul y]
        simp [hy]
    have hy : (((U.coeff d').coeff (m' + Finsupp.single a 1)).coeff k').coeff z' = 0 :=
      hU (m' + Finsupp.single a 1) k' z' hz'
    have hsign : (((((-1 : ℤˣ) ^ TauCeti.koszulExponent p m' (Finsupp.single a 1)) •
        (U.coeff d').coeff (m' + Finsupp.single a 1)).coeff k').coeff z') = 0 :=
      hu_zero _ _ k' z' hy
    have hC : ((m' a : LaurentPolynomial ℂ) + 1) =
        LaurentPolynomial.C ((m' a : ℂ) + 1) := by
      rw [map_add, map_natCast, map_one]
    rw [hC, LaurentPolynomial.coeff_C_mul, hsign, mul_zero]
  -- Product of two nonnegative-support series has nonnegative support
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
      (F : J → HahnSeries ℤ (LaurentPolynomial ℂ)) (s : Finset J) (a0 : ℤ),
      (∑ l ∈ s, F l).coeff a0 = ∑ l ∈ s, (F l).coeff a0 := by
    intro J _ F s a0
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
      simp [Finset.sum_insert hat, AddMonoidAlgebra.coeff_add]
  have hLP : ∀ {x y : LaurentPolynomial ℂ} {z' : ℤ}, (x * y).coeff z' ≠ 0 →
      ∃ z₁ z₂ : ℤ, z₁ + z₂ = z' ∧ x.coeff z₁ ≠ 0 ∧ y.coeff z₂ ≠ 0 := by
    intro x y z' h
    rw [AddMonoidAlgebra.coeff_mul] at h
    obtain ⟨m₁, hm₁, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨m₂, hm₂, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
    refine ⟨m₁, m₂, ?_, Finsupp.mem_support_iff.mp hm₁, Finsupp.mem_support_iff.mp hm₂⟩
    by_contra hne
    exact h₂ (ite_eq_right hne)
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
    have hfinS := TauCeti.NovikovSeries.finite_setOf_add_eq P Q d'
    have hs : (P * Q).coeff d' =
        ∑ p ∈ hfinS.toFinset, P.coeff p.1 * Q.coeff p.2 :=
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := hfinS.toFinset)
        (fun p hp => (Set.Finite.mem_toFinset hfinS).mp hp |>.1)
        (fun u v huv hu hv =>
          (Set.Finite.mem_toFinset hfinS).mpr ⟨huv, hu, hv⟩)
    rw [hs] at h
    rw [hSuperMvSum (J := DX × DX) (fun p => P.coeff p.1 * Q.coeff p.2)
      hfinS.toFinset m'] at h
    rw [hHahnSum] at h
    rw [hLPSum] at h
    obtain ⟨q, hqS, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hqq, -, -⟩ := (Set.Finite.mem_toFinset hfinS).mp hqS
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
    have hid : (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ))) ^ TauCeti.oddDegree p u.1 =
          1 := one_pow _
    have h1 : ∀ y : LaurentSeries (LaurentPolynomial ℂ),
        ((1 : LaurentSeries (LaurentPolynomial ℂ) →ₐ[LaurentSeries (LaurentPolynomial ℂ)]
          LaurentSeries (LaurentPolynomial ℂ)) y) = y := fun _ => rfl
    rw [hid, h1] at hV
    rw [HahnSeries.coeff_mul] at hV
    rw [hLPSum] at hV
    obtain ⟨ij, hijAnt, hij⟩ := Finset.exists_ne_zero_of_sum_ne_zero hV
    have hkk : ij.1 + ij.2 = k' := by
      have h := hijAnt
      rw [Finset.mem_antidiagonal] at h
      exact h.2.2
    obtain ⟨z₁, z₂, hzz, hx₁, hy₂⟩ := hLP hij
    exact ⟨q.1, q.2, u.1, u.2, ij.1, ij.2, z₁, z₂, hqq, hpm, hkk, hzz, hx₁, hy₂⟩
  have hprod_nonneg : ∀ (P Q : R),
      (∀ d' m' k' z', z' < 0 → coef P d' m' k' z' = 0) →
      (∀ d' m' k' z', z' < 0 → coef Q d' m' k' z' = 0) →
      ∀ d' m' k' z', z' < 0 → coef (P * Q) d' m' k' z' = 0 := by
    intro P Q hP hQ d' m' k' z' hz'
    rw [hcoef]
    by_contra hne
    obtain ⟨d1, d2, m1, m2, k1, k2, z1, z2, hdd, hmm, hkk, hzz, h1, h2⟩ :=
      atomNe P Q d' m' k' z' hne
    rcases lt_or_ge z1 0 with hlt | hge
    · have hP0 := hP d1 m1 k1 z1 hlt
      rw [hcoef] at hP0
      exact h1 hP0
    · have hlt2 : z2 < 0 := by omega
      have hQ0 := hQ d2 m2 k2 z2 hlt2
      rw [hcoef] at hQ0
      exact h2 hQ0
  -- Entries of B' and Ψ' and G have nonnegative support
  have hB'n : ∀ a0 b0 d' m' k' z', z' < 0 → coef (B' a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' hz'
    rw [hcoef, hB' a0 b0 d']
    exact hPDzero (B a0 b0) d' m' k' z'
      (fun m0 k0 z0 hz0 => hBn a0 b0 d' m0 k0 z0 hz0) hz'
  have hΨ'n : ∀ a0 b0 d' m' k' z', z' < 0 → coef (Ψ' a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' hz'
    rw [hcoef, hΨ' a0 b0 d']
    exact hPDzero (Ψ a0 b0) d' m' k' z'
      (fun m0 k0 z0 hz0 => hΨn a0 b0 d' m0 k0 z0 hz0) hz'
  have hTΨn : ∀ a0 b0 d' m' k' z', z' < 0 → coef ((T * Ψ) a0 b0) d' m' k' z' = 0 := by
    intro a0 b0 d' m' k' z' hz'
    rw [hcoef, Matrix.mul_apply,
      hsumF (J := K) (fun l => T a0 l * Ψ l b0) Finset.univ d' m' k' z']
    apply Finset.sum_eq_zero
    intro l hl
    exact hprod_nonneg (T a0 l) (Ψ l b0) (hTn a0 l) (hΨn l b0) d' m' k' z' hz'
  have hLHS : coef (Ψ' i j) d m k z = 0 := hΨ'n i j d m k z (by omega)
  have hSB : coef ((Ψ * B') i j) d m k (z + 1) = 0 := by
    rw [hcoef, Matrix.mul_apply,
      hsumF (J := K) (fun l => Ψ i l * B' l j) Finset.univ d m k (z + 1)]
    apply Finset.sum_eq_zero
    intro l hl
    exact hprod_nonneg (Ψ i l) (B' l j) (hΨn i l) (hB'n l j) d m k (z + 1) hz
  have hTP : coef ((T * Ψ') i j) d m k (z + 1) = 0 := by
    rw [hcoef, Matrix.mul_apply,
      hsumF (J := K) (fun l => T i l * Ψ' l j) Finset.univ d m k (z + 1)]
    apply Finset.sum_eq_zero
    intro l hl
    exact hprod_nonneg (T i l) (Ψ' l j) (hTn i l) (hΨ'n l j) d m k (z + 1) hz
  have hGn : coef (G i j) d m k (z + 1) = 0 := by
    rw [hcoef, hG i j d]
    exact hPDzero ((T * Ψ) i j) d m k (z + 1)
      (fun m0 k0 z0 hz0 => hTΨn i j d m0 k0 z0 hz0) hz
  have hRHS : coef ((Ψ * B' - (G - T * Ψ')) i j) d m k (z + 1) = 0 := by
    rw [hcoef]
    have hsub1 := hsubR ((Ψ * B') i j) ((G - T * Ψ') i j) d m k (z + 1)
    have hsub2 := hsubR (G i j) ((T * Ψ') i j) d m k (z + 1)
    have hSB' := hSB
    have hTP' := hTP
    have hGn' := hGn
    rw [hcoef] at hSB' hTP' hGn'
    rw [Matrix.sub_apply, hsub1, Matrix.sub_apply, hsub2, hSB', hTP', hGn']
    simp
  rw [hLHS, hRHS]

end HodgeAtoms
