module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.invertible_linear_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_weight_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.reconstruction_coordinate_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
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
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Invertibility of the actual translated Jacobian gives the unique admissible
inverse with the blowup weights in the translated target variables. -/
theorem iritaniActualCoordinateInverse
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
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let degV : K → ℤ := Sum.elim (fun i => i.1)
      (fun i => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ coords Ψ M, actual coords Ψ M →
    let f (i : K) := coords i - scalar (((coords i).coeff 0).coeff 0)
    IsUnit (Matrix.of fun i j : K => ((f i).coeff 0).coeff (Finsupp.single j 1)) →
    ∃ hInv : ∃! F, IsAdmissibleCoordinateInverse p e f F,
    let F := iritaniCoordinateInverse p e f hInv
    ∀ i d m k, (((F i).coeff d).coeff m).coeff k ≠ 0 →
      lattice.1.2.2.2 (d.val, 0) + m.sum (fun j a => (a : ℤ) * (2 - deg j)) +
        (if Even r then -2 else -1) * k + 2 * (0 : ℤ) = 2 - degV i := by
  intro K DX e p S₀ ux uz scalar lattice degV deg actual hbasis coords Ψ M hactual f hu
  have hp : ∀ d : DX, d ≠ 0 → 0 < e d :=
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1
  have hfin : ∀ c : ℝ, {d : DX | e d < c}.Finite :=
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2
  have hf0 : ∀ i, ((f i).coeff 0).coeff 0 = 0 := by
    intro i
    dsimp only [f, scalar]
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C, sub_self]
  have h2 : ∀ a : LaurentSeries ℂ, a + a = 0 → a = 0 := fun a ha =>
    HahnSeries.ext (funext fun k => by
      have h := congrArg (fun x : LaurentSeries ℂ => x.coeff k) ha
      exact add_self_eq_zero.mp (HahnSeries.coeff_add.symm.trans h))
  have hpar := reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual
  obtain ⟨hInv, hinj⟩ := admissibleInverse_of_isUnit_linear (inst := inferInstanceAs (DecidableEq (Idx(ιX,ιZ,r)))) p e hp hfin h2 f hf0 hpar hu
  refine ⟨hInv, ?_⟩
  intro F i
  let gr : DX →+ ℤ := lattice.1.2.2.2.comp (DX.subtype.prod 0)
  let bulk (w : K → ℤ) : (K →₀ ℕ) →+ ℤ :=
    { toFun := fun m => m.sum fun j a => (a : ℤ) * (2 - w j)
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun a b => Finsupp.sum_add_index'
        (fun _ => by rw [Nat.cast_zero, zero_mul])
        fun _ _ _ => by rw [Nat.cast_add, add_mul] }
  let W (w : K → ℤ) := gr.coprod (bulk w)
  have wsingle (w : K → ℤ) (j : K) : W w (0,Finsupp.single j 1) = 2 - w j := by
    change gr 0 + (Finsupp.single j (1 : ℕ)).sum (fun a b => (b : ℤ) * (2 - w a)) = _
    rw [map_zero, zero_add, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]
  have hq (d : DX) : W deg (d,0) = W degV (d,0) := by
    change gr d + bulk deg 0 = gr d + bulk degV 0
    rw [map_zero, map_zero]
  let du : ℤ := if Even r then -2 else -1
  have hf : ∀ j d m k, (((f j).coeff d).coeff m).coeff k ≠ 0 →
      W degV (d,m) + du * k = W deg (0,Finsupp.single j 1) := by
    intro j d m k hn
    rw [wsingle]
    exact reconstructionCoordinate_weight X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hactual j d m k hn
  let x : S₀ := TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
  have hx : ∀ d m k, ((x.coeff d).coeff m).coeff k ≠ 0 → W degV (d,m) + du * k = 2 - degV i := by
    intro d m k hn
    dsimp only [x] at hn
    by_cases hd : d = 0
    · subst d
      rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_X] at hn
      split_ifs at hn with hm
      · rw [HahnSeries.coeff_one] at hn
        split_ifs at hn with hk
        · rw [hm, hk, mul_zero, add_zero, wsingle]
        · exact absurd rfl hn
      · exact absurd rfl hn
    · rw [TauCeti.NovikovSeries.coeff_single_of_ne hd] at hn
      exact absurd rfl hn
  have hsub := ((isAdmissibleCoordinateInverse_iff p e f F).mp
    (iritaniCoordinateInverse_spec p e f hInv) i).2.2
  intro d m k hn
  rw [mul_zero, add_zero]
  exact novikovSuperSubstitution_reflect_weight p e hp hfin du (W deg) (W degV)
    hq f hf0 hf hinj (F i) x hsub (2 - degV i) hx d m k hn

end HodgeAtoms
