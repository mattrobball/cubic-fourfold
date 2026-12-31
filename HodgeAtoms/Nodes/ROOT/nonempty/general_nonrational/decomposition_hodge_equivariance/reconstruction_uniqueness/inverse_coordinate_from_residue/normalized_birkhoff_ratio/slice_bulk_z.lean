module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.signed_pderiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.bulk_matrix_leibniz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_regular
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.def.iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_center_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_source_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.row_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_bulk_center_star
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

/-- The bulk comparison at nonnegative output powers in the rows for the centre branches, including the branch character. -/
theorem iritaniActualComparison_sliceBulk_Z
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
    ∀ (i : Σ q, Fin (r - 1) × ιZ q) (j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ),
      coef (Ψ' (Sum.inr i) j) d m k ((w : ℤ) - 1) = coef ((Ψ * B' - (G - T * Ψ')) (Sum.inr i) j) d m k (w : ℤ) := by
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
    loopConst actual hbasis coords Ψ M hactual f gen desc hblow B hloopB hBcoef T₁ hloopT₁ hT₁coef
    T hsubT a bulkD Ψ' B' G hΨ' hB' hG i j d m k w
  obtain ⟨q,t,u⟩ := i
  let i : Σ q, ιZ q := ⟨q,u⟩
  by_cases hm : TauCeti.OddSquarefree p m
  case neg =>
    have hz (u : R) (z : ℤ) : coef u d m k z = 0 := by
      dsimp only [coef]
      rw [(u.coeff d).coeff_eq_zero_of_not_oddSquarefree hm]
      simp
    rw [hz, hz]
  obtain ⟨v,nY,nX,cY,cX,dY,dX,BY,BX,corY,corX,hv,hcY,hcX,hY,hX,hconn⟩ :=
    sliceBulk_center_restricted X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hbasis coords Ψ M hactual
  obtain ⟨T',W,hT',hW,hprod⟩ := descendant_bulk_matrix_leibniz (AlgHom.id _ _) p e a
    T Ψ Ψ' G hΨ' hG
  let cn := masterCenterNormalData X I r hr codimension
  let IZ := Σ q, ιZ q
  let HX := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  let pick (u : IZ) : K := .inr ⟨u.1,t,u.2⟩
  let basisVec (i : IZ) : HX := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
    (DirectSum.of _ i.1 (bZ i.1 i.2))
  obtain ⟨_,_,_,_,_,base,_,hbase,_⟩ := (iritaniReconstructionInputSeries_def X I r hr codimension g
    ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hactual
  have hpar := fun (r₀ : IZ) => iritaniActualComparison_row_parity X I r hr codimension g
    ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual (pick r₀)
  have hs := sliceBulk_source_image X I r hr codimension g ampleX h bX bZ hUnitX hUnitZ
    bXt hbasis Ψ desc hblow B hloopB hBcoef a B' hB'
    IZ HX pick basisVec hpar base hbase (v t) (hv t) nY cY dY BY corY hcY hY i j d m k w hm
  have ht := sliceBulk_center_star X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hbasis coords Ψ M hactual T₁ hloopT₁ hT₁coef T hsubT a T' W hT' hW
    t hpar base hbase (v t) (hv t) nX cX dX BX corX hcX hX i j d m k w hm
  have hint_odd_zmod : ∀ x : ℤ, Odd x ↔ (x : ZMod 2) = 1 := by
    intro x
    rw [Int.odd_iff]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hdiv : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := by
      have hq : x = 2 * (x / 2) + x % 2 := by omega
      conv_lhs => rw [hq]
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [hdiv]
    rcases Int.emod_two_eq_zero_or_one x with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hp (t : K) : Odd (deg t) ↔ p t = 1 := by
    rw [hint_odd_zmod]
    cases t <;> simp [deg,p]
  have hn : ¬ ∃ t, Odd (deg t) ∧ 1 < m t := by
    rintro ⟨t,ho,hgt⟩
    exact not_lt.mpr ((TauCeti.oddSquarefree_iff.mp hm) t ((hp t).mp ho)) hgt
  let δ : K → ℕ := Sum.elim (fun t => t.1) (fun t => t.1)
  have he := hconn a j (d.val,k) m t
  dsimp only at he hs
  rw [bulkVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ hn] at he
  have hc := congrArg (fun u : Polynomial HX => base.repr (u.coeff w) i) he
  rw [Polynomial.coeff_add, map_add, Finsupp.add_apply, ht] at hc
  have hd : base.repr ((bulkDerivV1 deg a (v t j) (d.val,k) m).coeff w) i =
      (-1 : ℂ) ^ (TauCeti.oddDegree p (Finsupp.single a 1) * (δ j + 1)) *
        ((-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) * coef (Ψ' (pick i) j) d m k ((w : ℤ)-1)) := by
    let ev : LaurentSeries (LaurentPolynomial ℂ) →+ ℂ :=
      { toFun := fun u => (u.coeff k).coeff ((w : ℤ)-1)
        map_zero' := by simp
        map_add' := by intro x y; rw [HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add]; rfl }
    have hd := descendant_signed_pderiv deg p hp ((Ψ (pick i) j).coeff d) ev m a i.1 (δ j)
      (hpar i j d _ k _)
    rw [← hΨ'] at hd
    refine Eq.trans ?_ hd
    cases w with
    | zero =>
      have hz := iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ
        hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual (pick i) j d
        (m + Finsupp.single a 1) k (0 - 1) (by decide)
      simp [bulkDerivV1_coeff_zero, ev]
      exact Or.inr (by simpa using hz)
    | succ n =>
      rw [bulkDerivV1_coeff_succ, map_smul, Finsupp.smul_apply, smul_eq_mul, hv]
      simp_rw [← hbase]
      rw [Module.Basis.repr_sum_self, dite_eq_left d.property]
      simp [ev,p,pick]
  rw [hd] at hc
  have hstride : ((if Even r then 1 else 2 : ℕ) : ℤ) = (if Even r then 1 else 2) := by split <;> rfl
  simp only [hstride] at hc
  have hall := hc.trans hs
  rw [hprod, Matrix.sub_apply]
  have hsub (u v : R) : coef (u - v) d m k w = coef u d m k w - coef v d m k w := by
    change ((((u.coeff d).coeff m - (v.coeff d).coeff m).coeff k).coeff (w : ℤ)) = _
    rw [HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub]
    rfl
  rw [hsub, eq_sub_iff_add_eq]
  apply mul_left_cancel₀ (pow_ne_zero (TauCeti.oddDegree p m * i.1) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  apply mul_left_cancel₀ (pow_ne_zero (TauCeti.oddDegree p (Finsupp.single a 1) * (δ j + 1))
    (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [mul_add (R := ℂ), mul_add (R := ℂ)]
  exact hall

end HodgeAtoms
