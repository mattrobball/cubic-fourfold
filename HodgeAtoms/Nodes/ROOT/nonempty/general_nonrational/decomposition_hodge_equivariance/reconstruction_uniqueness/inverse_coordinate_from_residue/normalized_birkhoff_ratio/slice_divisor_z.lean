module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.actual_regular
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_center_restricted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.row_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_source_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_center_star
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
import HodgeAtoms.Nodes.def.iritani.reconstruction_input_series.api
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

/-- The divisor comparison at nonnegative output powers in the rows for the centre branches, including the branch character. -/
theorem iritaniActualComparison_sliceDivisor_Z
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
    ∀ (i : Σ q, Fin (r - 1) × ιZ q) (j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ),
      (∀ a, Odd (deg a) → m a ≤ 1) →
      (e d : ℂ) * coef (Ψ (Sum.inr i) j) d m k ((w : ℤ) - 1) =
        coef ((Ψ * (constMatrix cupBlowup + B') - (constMatrix cupBase + T') * Ψ) (Sum.inr i) j)
          d m k (w : ℤ) := by
  intro K DX e p S₀ R ux uz origin scalar coef Xt deg stride s ex Rpow originPow coefPow blowSol
    chow rationalize cl mk ξ hξ loopConst constMatrix cupBase cupBlowup actual hbasis coords Ψ M hactual
    f gen desc hblow B hloopB hBcoef T₁ hloopT₁ hT₁coef T hsubT energyD B' T' hB' hT'
    i j d m k w hgood
  obtain ⟨q,t,u⟩ := i
  let i : Σ q, ιZ q := ⟨q,u⟩
  let χ : N₁[X.over] →+ ℂ := Complex.ofRealHom.toAddMonoidHom.comp
    (ampleCurveEnergy X.structureMap ampleX)
  let wt : (N₁[X.over] × ℤ) →+ ℂ := χ.comp (AddMonoidHom.fst _ _)
  have hwt (l) : wt l = (ampleCurveEnergy X.structureMap ampleX l.1 : ℂ) := rfl
  obtain ⟨v,nY,nX,cY,cX,dY,dX,BY,BX,corY,corX,hv,hcY,hcX,hY,hX,hconn⟩ :=
    sliceDivisor_center_restricted X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
      frame P one hOne hP bXt hbasis coords Ψ M hactual ξ χ hξ wt (fun _ => rfl) (fun _ => map_zero χ)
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
  have hp (t : K) : Odd (deg t) ↔ p t = 1 := by
    rw [← ZMod.intCast_eq_one_iff_odd]
    cases t <;> simp [deg,p]
  have hm : TauCeti.OddSquarefree p m := TauCeti.oddSquarefree_iff.mpr fun t h =>
    hgood t ((hp t).mpr h)
  have hs := sliceDivisor_source_image X I r hr codimension g ampleX h bX bZ hUnitX hUnitZ
    bXt IZ HX pick basisVec ξ hξ hbasis Ψ desc hblow B hloopB hBcoef B' hB' wt hwt
    hpar base hbase (v t) (hv t) nY cY dY BY corY hcY hY i j d m k w hm
  have ht := sliceDivisor_center_star X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ
    frame P one hOne hP bXt hbasis coords Ψ M hactual ξ hξ wt hwt T₁ hloopT₁ hT₁coef T hsubT T' hT'
    t hpar base hbase (v t) (hv t) nX cX dX BX corX hcX hX i j d m k w hm
  have hn : ¬ ∃ t, Odd (deg t) ∧ 1 < m t := by
    rintro ⟨t,ho,hgt⟩
    exact not_lt.mpr (hgood t ho) hgt
  have he := hconn t j (d.val,k) m
  dsimp only at he hs
  rw [divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn] at he
  have hc := congrArg (fun u : Polynomial HX => base.repr (u.coeff w) i) he
  rw [Polynomial.coeff_add, map_add, Finsupp.add_apply, ht] at hc
  have hd : base.repr ((Polynomial.X * (wt (d.val,k) • v t j (d.val,k) m)).coeff w) i =
      (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
        ((e d : ℂ) * coef (Ψ (pick i) j) d m k ((w : ℤ)-1)) := by
    cases w with
    | zero =>
      have hz := iritaniActualComparison_nonneg X I r hr codimension g ampleX ampleW h bX bZ
        hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual (pick i) j d
        m k (0 - 1) (by decide)
      simp only [Polynomial.coeff_X_mul_zero,map_zero,Finsupp.zero_apply,Nat.cast_zero]
      change 0 = _ * (_ * (((((Ψ (pick i) j).coeff d).coeff m).coeff k).coeff (0 - 1)))
      rw [hz,mul_zero,mul_zero]
    | succ n =>
      rw [Polynomial.coeff_X_mul,Polynomial.coeff_smul,map_smul,Finsupp.smul_apply,smul_eq_mul,hv]
      simp_rw [← hbase]
      rw [Module.Basis.repr_sum_self, dite_eq_left d.property, Nat.cast_succ,add_sub_cancel_right]
      exact mul_left_comm _ _ _
  rw [hd] at hc
  have hstride : ((if Even r then 1 else 2 : ℕ) : ℤ) = (if Even r then 1 else 2) := by split <;> rfl
  simp only [hstride] at hc
  have hall := hc.trans hs
  rw [Matrix.sub_apply]
  have hsub (u v : R) : coef (u - v) d m k w = coef u d m k w - coef v d m k w := by
    change ((((u.coeff d).coeff m - (v.coeff d).coeff m).coeff k).coeff (w : ℤ)) = _
    rw [HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub]
    rfl
  rw [hsub, eq_sub_iff_add_eq]
  apply mul_left_cancel₀ (pow_ne_zero (TauCeti.oddDegree p m * i.1) (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
  rw [mul_add]
  exact hall
end HodgeAtoms
