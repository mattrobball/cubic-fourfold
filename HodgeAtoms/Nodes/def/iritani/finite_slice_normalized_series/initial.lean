module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.«def».iritani.finite_slice_blowup_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Summing over the coordinates of a slice class in the master variables is the double sum
over the polynomial frame. -/
theorem finsupp_sum_polynomialFrame {N : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    (v : Fin N →₀ Polynomial ℂ) (f : Fin N ×ₗ ℕ → M) :
    ((v.sum fun i p => p.sum fun n a => Finsupp.single (toLex (i, n)) a) :
      (Fin N ×ₗ ℕ) →₀ ℂ).sum (fun j a => a • f j) =
      v.sum fun i p => p.sum fun n a => a • f (toLex (i, n)) := by
  refine Eq.trans (b := Finsupp.linearCombination ℂ f (v.sum fun i p =>
    p.sum fun n a => Finsupp.single (toLex (i, n)) a)) rfl ?_
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, map_sum]
  refine Eq.trans ?_ (Polynomial.sum_def _ _).symm
  exact Finset.sum_congr rfl fun n _ => Finsupp.linearCombination_single ℂ _ _

/-- At the curve class zero the normalized blowup map has no constant term, and its linear part
is the identity in the dual slice coordinates. -/
theorem finiteSliceNormalizedSeries_blowup_initial
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      (hb1 : b one = 1) → (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
        (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P),
        let K := (Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)
        ∀ (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing
          (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)),
        (∀ α, bXt α = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ α) →
        ∀ (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp),
        let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
        let D := lattice.2.1.1
        let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
        let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
        let R := TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
        let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b one degree hb1 hbdeg P hP bXt ω
        (∀ α : K, ((maps.1 α).coeff 0).coeff 0 = 0) ∧
        ∀ α β : K, ((maps.1 α).coeff 0).coeff (Finsupp.single β 1) = if α = β then 1 else 0 := by
  classical
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F A H J bulk b one degree hb1 hbdeg P hP K bXt hbXt ω lattice D energy parity R maps
  obtain ⟨hconst, -, hlin⟩ := blowupMapTaylor X I r hr codimension g h bX bZ hUnitX hUnitZ N
    b one degree hb1 hbdeg P hP
  have hexp (k : ℤ) : (0 : D).val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1]) =
      (-(k / ((r - 1 : ℕ) : ℤ))) • grading_and_scalar_roots.qExponent _ := by
    rw [neg_smul, ← smul_neg]
    refine (zero_add _).trans (congrArg _ (Prod.ext neg_zero.symm (funext fun i => ?_)))
    fin_cases i <;> rfl
  have hco (α : K) (n : K →₀ ℕ) (k : ℤ) : (((maps.1 α).coeff 0).coeff n).coeff k =
      if ((r - 1 : ℕ) : ℤ) ∣ k then
        bXt.repr (finiteSliceRestrictionCoefficient parity (finiteSliceMasterCoordinates X I r hr
          codimension g h bX bZ hUnitX hUnitZ N b) (P.blowup.primary
            ((-(k / ((r - 1 : ℕ) : ℤ))) • grading_and_scalar_roots.qExponent _)) n) α
      else 0 := by
    rw [← hexp k]
    refine ((finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
    hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).1 α 0 n k).trans ?_
    rw [finiteSliceBlowupMap_def]
  refine ⟨fun α => HahnSeries.ext (funext fun k => ?_), fun α β =>
    HahnSeries.ext (funext fun k => ?_)⟩
  · have h0 : P.blowup.primary ((-(k / ((r - 1 : ℕ) : ℤ))) •
        grading_and_scalar_roots.qExponent _) 0 = 0 := hconst _
    rw [hco, finiteSliceRestrictionCoefficient_zero, h0, map_zero]
    split_ifs <;> rfl
  · have hr1 : ((r - 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hs : (finiteSliceMasterCoordinates X I r hr codimension g h bX bZ hUnitX hUnitZ N b β).sum
        (fun j a => a • P.blowup.primary ((-(k / ((r - 1 : ℕ) : ℤ))) •
          grading_and_scalar_roots.qExponent _) (Finsupp.single j 1)) =
        if -(k / ((r - 1 : ℕ) : ℤ)) = 0 then bXt β else 0 := by
      rw [hbXt β, finiteSliceKirwanClasses_def, finiteSliceMasterCoordinates_def]
      exact (finsupp_sum_polynomialFrame _ _).trans (hlin _ _)
    rw [hco, finiteSliceRestrictionCoefficient_single, hs]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left (dvd_zero _), ite_eq_left (by rw [Int.zero_ediv, neg_zero]),
        Module.Basis.repr_self]
      by_cases hαβ : α = β
      · rw [ite_eq_left hαβ, hαβ, Finsupp.single_eq_same]
        exact (HahnSeries.coeff_one.trans (ite_eq_left rfl)).symm
      · rw [ite_eq_right hαβ, Finsupp.single_eq_of_ne hαβ]
        rfl
    · have h1 {inst : Decidable (α = β)} :
          (@ite _ (α = β) inst (1 : LaurentSeries ℂ) 0).coeff k = 0 := by
        by_cases hαβ : α = β
        · rw [ite_eq_left hαβ]
          exact HahnSeries.coeff_one.trans (ite_eq_right hk)
        · rw [ite_eq_right hαβ]
          rfl
      refine Eq.trans ?_ h1.symm
      by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
      · rw [ite_eq_left hd, ite_eq_right, map_zero]
        · rfl
        · intro h0
          refine hk ?_
          rw [← Int.ediv_mul_cancel hd, neg_eq_zero.mp h0, zero_mul]
      · rw [ite_eq_right hd]

end HodgeAtoms
