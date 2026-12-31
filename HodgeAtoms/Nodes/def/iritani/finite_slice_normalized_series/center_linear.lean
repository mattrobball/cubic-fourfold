module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75»
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.initial
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.finite_slice_master_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.change.«8622b0007de7b5b1f8b68e75».api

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

/-- **First-order terms of the normalized center maps.** At zero curve class the coefficients of
the derivative of `η_j` in a slice variable are the coordinates of the Taylor derivative of the
center map: the constant terms of `η_j` do not contribute. -/
theorem finiteSliceNormalizedSeries_center_linear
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
        ∀ (j : Fin (r - 1)) (m : Σ q, ιZ q) (β : K) (k : ℤ),
          (((maps.2.2 j m).coeff 0).coeff (Finsupp.single β 1)).coeff k =
            (bZ m.1).repr ((centerMapTaylorDerivative X I r hr codimension g h bX bZ hUnitX hUnitZ N
              b one degree hb1 hbdeg P hP j β k) m.1) m.2 := by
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
  intro j m β k
  refine ((finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
    hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).2.2 j m 0 (Finsupp.single β 1) k).trans ?_
  rw [(masterCenterNormalData_inducedTopCat_id X I r hr codimension).1]
  refine (congrArg (fun x => (bZ m.1).repr x m.2) (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (TopCat.singularCohomologyMap_id _ _)) _)).trans ?_
  refine congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ =>
    (bZ m.1).repr (x m.1) m.2) ?_
  rw [finiteSliceCenterMap_def]
  dsimp only
  have hne : (Finsupp.single β 1 : ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q)) →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  rw [ite_eq_right fun h1 => hne h1.2.2, ite_eq_right fun h1 => hne h1.2.2, add_zero, sub_zero,
    finiteSliceRestrictionCoefficient_single, finiteSliceMasterCoordinates_def]
  exact (finsupp_sum_polynomialFrame _ _).trans
    (centerMapTaylorDerivative_def X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg P hP j β k).symm

end HodgeAtoms
