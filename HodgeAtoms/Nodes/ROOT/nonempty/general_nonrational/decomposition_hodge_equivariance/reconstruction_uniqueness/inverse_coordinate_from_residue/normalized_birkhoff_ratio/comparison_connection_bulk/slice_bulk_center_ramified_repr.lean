module

import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.tangent_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open TauCeti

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

/-- Both constant corrections for the normalized center map after ramification. -/
@[blueprint "HodgeAtoms.slice_bulk_center_ramified_repr"]
theorem slice_bulk_center_ramified_repr
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let IZ := Σ d, ιZ d
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let cn := masterCenterNormalData X I r hr codimension
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    let stride : ℕ := if Even r then 1 else 2
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let τZ_slice (j : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      if l.1 ∈ Wdeg ∧ (stride : ℤ) ∣ l.2 then
        letI : IsIntegral X.over.left := X.isIntegral
        letI : Smooth X.over.hom := X.smooth
        letI : ModObj (Torus).X W[X.over,I] := g.action
        letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
          CategoryTheory.Hom.mulAction (𝟙_ (Over S))
        letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
          MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
        letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
        letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
          Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
        finiteSliceRestrictionCoefficient p
          (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis)
          ((P.center j).primary (l.1, l.2 / (stride : ℤ))) m
      else 0
    ∀ (t : Fin (r - 1)) (i : IZ) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ),
      (if (stride : ℤ) ∣ k then (((maps.2.2 t i).coeff d).coeff m).coeff (k / stride) else 0) =
        (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
          (τZ_slice t (d.val, k) m)) i.1) i.2 +
        (if d = 0 ∧ k = 0 ∧ m = 0 then
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
              (masterCenterBranchShift X I r hr codimension t))) i.1) i.2
        else 0) -
        (if d = 0 ∧ k = -(stride : ℤ) ∧ m = 0 then
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • (1 : HZ))) i.1) i.2
        else 0) := by
  intro K IZ p uX uZ cn maps Wdeg stride L HZ τZ_slice
  classical
  let : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  let : Smooth X.over.hom := X.smooth
  let : IsProjective X.over.hom := X.projective
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  have hstride_pos_nat : 0 < stride := by
    by_cases h : Even r <;> simp [stride, h]
  have hstride_pos : (0 : ℤ) < (stride : ℤ) := by exact_mod_cast hstride_pos_nat
  have hcoeff := finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ uX uZ N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let : SmoothOfRelativeDimension cn.2.2.1 (Z[X.over,I]).hom := cn.2.2.2.1
  let : T2Space (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
  let : SecondCountableTopology (ComplexPoint Z[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
  have hhj_eq : ∀ (t : Fin (r - 1)) (q : ℕ),
      (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (masterCenterBranchShift X I r hr codimension t)) q =
      (DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) 2).hom
          (fourierInitialConstants X.over I cn.2.2.1 r t.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2)) q := by
    intro t q
    rw [masterCenterBranchShift_def]
    exact congrArg (fun x : HZ => x q) (ordinaryCohomologyPullback_of
      (Point.continuousMap cn.2.1.hom) 2
      (fourierInitialConstants X.over I cn.2.2.1 r t.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2)
  intro t i d m k
  ·
    have hinv_pb : ∀ x : HZ, ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv) x = x :=
      comparison_center_inv_pullback X I r hr codimension
    have hmap_inv : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) i.1).hom = LinearMap.id := by
      change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (𝟙 _) i.1).hom = LinearMap.id
      rw [TopCat.singularCohomologyMap_id]; rfl
    rw [hinv_pb, hinv_pb, hinv_pb]
    by_cases hdiv : (stride : ℤ) ∣ k
    · rw [ite_eq_left hdiv, hcoeff.2.2 t i d m (k / stride), hmap_inv]
      have hcf := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (finiteSliceCenterMap_def X I r hr codimension g h bX bZ uX uZ N)
        frame.basis) frame.degree) P) inferInstance) inferInstance) t) d.val) (k / stride)) m
      dsimp only at hcf
      change (bZ i.1).repr ((finiteSliceCenterMap X I r hr codimension g h bX bZ uX uZ N
        frame.basis frame.degree P inferInstance inferInstance t d.val (k / stride) m) i.1) i.2 = _
      rw [hcf]
      have hd0_iff : d.val = 0 ↔ d = 0 := ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
      have hk0_iff : k / (stride : ℤ) = 0 ↔ k = 0 := by
        obtain ⟨q, rfl⟩ := hdiv
        rw [Int.mul_ediv_cancel_left _ (ne_of_gt hstride_pos)]
        exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.mp h).resolve_left (ne_of_gt hstride_pos)⟩
      have hkm1_iff : k / (stride : ℤ) = -1 ↔ k = -(stride : ℤ) := by
        obtain ⟨q, rfl⟩ := hdiv
        rw [Int.mul_ediv_cancel_left _ (ne_of_gt hstride_pos)]
        constructor
        · intro h; rw [h]; ring
        · intro h; apply mul_left_cancel₀ (ne_of_gt hstride_pos); linarith
      have hτZ_eq : τZ_slice t (d.val, k) m =
          finiteSliceRestrictionCoefficient p
            (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ uX uZ N frame.basis)
            ((P.center t).primary (d.val, k / stride)) m := by
        dsimp only [τZ_slice]; rw [ite_eq_left ⟨d.property, hdiv⟩]
      let c : HZ →ₗ[ℂ] ℂ := ((bZ i.1).coord i.2).comp
        (DirectSum.component ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint cn.1.over)) q) i.1)
      have hzero : (bZ i.1).repr ((0 : HZ) i.1) i.2 = 0 := map_zero c
      rw [hτZ_eq]
      have hlin (x y z : HZ) :
          (bZ i.1).repr ((x + y - z) i.1) i.2 =
          (bZ i.1).repr (x i.1) i.2 + (bZ i.1).repr (y i.1) i.2 -
          (bZ i.1).repr (z i.1) i.2 := by
        change c (x + y - z) = c x + c y - c z
        rw [map_sub, map_add]
      rw [hlin]
      congr 1
      · congr 1
        by_cases h0 : d = 0 ∧ k = 0 ∧ m = 0
        · rw [ite_eq_left ⟨hd0_iff.mpr h0.1, hk0_iff.mpr h0.2.1, h0.2.2⟩, ite_eq_left h0]
          exact congrArg (fun y => (bZ i.1).repr y i.2) (hhj_eq t i.1).symm
        · rw [ite_eq_right (fun hc => h0 ⟨hd0_iff.mp hc.1, hk0_iff.mp hc.2.1, hc.2.2⟩),
            ite_eq_right h0, hzero]
      · by_cases h1 : d = 0 ∧ k = -(stride : ℤ) ∧ m = 0
        · rw [ite_eq_left ⟨hd0_iff.mpr h1.1, hkm1_iff.mpr h1.2.1, h1.2.2⟩, ite_eq_left h1] <;> rfl
        · rw [ite_eq_right (fun hc => h1 ⟨hd0_iff.mp hc.1, hkm1_iff.mp hc.2.1, hc.2.2⟩),
            ite_eq_right h1, hzero]
    · rw [ite_eq_right hdiv]
      have hτZ_0 : τZ_slice t (d.val, k) m = 0 := by
        dsimp only [τZ_slice]; rw [ite_eq_right (fun hc => hdiv hc.2)]
      have hnot0 : ¬ (d = 0 ∧ k = 0 ∧ m = 0) := fun hc => hdiv (by rw [hc.2.1]; exact dvd_zero _)
      have hnot1 : ¬ (d = 0 ∧ k = -(stride : ℤ) ∧ m = 0) :=
        fun hc => hdiv (by rw [hc.2.1]; exact dvd_neg.mpr (dvd_refl _))
      have hzero : (bZ i.1).repr ((0 : HZ) i.1) i.2 = 0 := by
        change (bZ i.1).repr 0 i.2 = 0
        rw [map_zero, Finsupp.zero_apply]
      rw [hτZ_0, ite_eq_right hnot0, ite_eq_right hnot1, add_zero, sub_zero]
      exact hzero.symm

end HodgeAtoms
