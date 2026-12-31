module

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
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

/-- At the origin the target series give the source primary coefficients
and the shifted branch coefficients, in the degreewise bases. -/
theorem finiteSliceNormalizedSeries_target_origin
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
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let cn := masterCenterNormalData X I r hr codimension
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let hj (j : Fin (r - 1)) : HC := ordinaryCohomologyPullback ℂ
      (Point.continuousMap cn.2.1.hom) (masterCenterBranchShift X I r hr codimension j)
    let shift (j : Fin (r - 1)) : HC := (((r : ℂ) - 1) * lambdaPhase r j.val) • (1 : HC)
    let eta (j : Fin (r - 1)) (k : ℤ) :=
      (if k = 0 then hj j else 0) + (P.center j).primary (0,k) 0 -
        (if k = -1 then shift j else 0)
    let d : ℤ := (r - 1 : ℕ)
    (∀ (i : Σ q, ιX q) (k : ℤ), (((maps.2.1 i).coeff 0).coeff 0).coeff k =
      if d ∣ k then (bX i.1).repr (P.source.primary ((-(k / d)) • qExponent _) 0 i.1) i.2
      else 0) ∧
    (∀ j (i : Σ q, ιZ q) (k : ℤ), (((maps.2.2 j i).coeff 0).coeff 0).coeff k =
      (bZ i.1).repr ((ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.inv) (eta j k)) i.1) i.2) := by
  intro ux uz maps cn HC hj shift eta d
  obtain ⟨-, hx, hz⟩ := finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  constructor
  · intro i k
    refine (hx i 0 0 k).trans ?_
    have ha : ((0, ![0,-1,1]) : N₁[X.over] × (Fin 3 → ℤ)) = -qExponent _ := by
      apply Prod.ext
      · exact (neg_zero : -(0 : N₁[X.over]) = 0).symm
      · funext j
        fin_cases j <;> norm_num [show qExponent N₁[X.over] =
          (0, fun a : Fin 3 => if a.val = 1 then (1 : ℤ) else if a.val = 2 then -1 else 0) from rfl]
    rw [finiteSliceBaseMap_def]
    dsimp only
    rw [finiteSliceRestrictionCoefficient_zero, ha]
    have hn : (k / d) • -qExponent N₁[X.over] = (-(k / d)) • qExponent N₁[X.over] :=
      (zsmul_neg _ _).trans (neg_zsmul _ _).symm
    change (if d ∣ k then (bX i.1).repr
      (P.source.primary (0 + (k / d) • -qExponent _) 0 i.1) i.2 else 0) = _
    rw [zero_add]
    exact congrArg (fun z : N₁[X.over] × (Fin 3 → ℤ) =>
      if d ∣ k then (bX i.1).repr (P.source.primary z 0 i.1) i.2 else 0) hn
  · intro j i k
    refine (hz j i 0 0 k).trans ?_
    have he : finiteSliceCenterMap X I r hr codimension g h bX bZ ux uz N
        frame.basis frame.degree P inferInstance inferInstance j 0 k 0 = eta j k := by
      rw [finiteSliceCenterMap_def]
      dsimp only [eta, shift, hj]
      rw [finiteSliceRestrictionCoefficient_zero, masterCenterBranchShift_def]
      dsimp only
      rw [ordinaryCohomologyPullback_of, DirectSum.lof_eq_of, Nat.cast_sub (by omega : 1 ≤ r),
        Nat.cast_one]
      simp only [eq_self, true_and, and_true]
      rw [add_comm ((P.center j).primary (0,k) 0)]
    erw [he]
    exact congrArg (fun x => (bZ i.1).repr x i.2)
      (Stack.ordinaryCohomologyPullback_apply ℂ
        (TopCat.ofHom (Point.continuousMap cn.2.1.inv)) (eta j k) i.1).symm

end HodgeAtoms
