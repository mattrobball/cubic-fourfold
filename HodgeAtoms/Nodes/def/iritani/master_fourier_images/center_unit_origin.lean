module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A master Fourier dressed series with constant unit input at `(d, m) = (0, 0)` has
`f 0 0 = 1`. -/
theorem masterFourierDressedSeries_unit_zero_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        f 0 0 = 1 := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  intro F H A
  let : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  intro b one degree hone f hf
  obtain ⟨amp, B, cor, _, hexp⟩ := masterFourierDressedSeries_exists X I g N b degree _ f hf
  let : Finset.HasAntidiagonal (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) :=
    effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap amp
  have hanti0 := effectiveCurveAntidiagonal_zero (masterEquivariantTarget X I).structureMap amp
  have hcoeff : ∀ i : ℤ,
      fundamentalSolutionTangentCoefficient B
        (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1))
        cor b (fun a => decide (degree a % 2 = 1))
        (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) 0 0 i =
      if i = 0 then (1 : H) else 0 := by
    intro i
    rw [fundamentalSolutionTangentCoefficient_zero_zero B _ _ cor b _ _ hanti0 i]
    rw [ite_eq_left ⟨rfl, rfl⟩, Finsupp.sum_single_index (by simp)]
    by_cases hi : i = 0
    · subst hi
      simp [hone]
    · have hne : ((0 : ℕ) : ℤ) ≠ i := fun h => hi h.symm
      rw [ite_eq_right hne]
      exact (ite_eq_right hi).symm
  have hf0 : BorelLoopExpansionAtInfinity F ℂ (f 0 0) (fun i => if i = 0 then (1 : H) else 0) := by
    convert hexp 0 0 using 1
    funext i
    exact (hcoeff i).symm
  have h1 : BorelLoopExpansionAtInfinity F ℂ (1 : LocalizedBorelLoopCohomology F ℂ)
      (fun i => if i = 0 then (1 : H) else 0) := by
    have hp := borelPolynomialExpansionAtInfinity (Y := F) (R := ℂ) (Polynomial.C (1 : H))
    have hEq1 : ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (Polynomial.C (1 : H) : BorelLoopCohomologyRing F ℂ)) = 1 := by
      rw [map_one]
      exact Algebra.TensorProduct.one_def.symm
    have hEq2 : (fun i : ℤ => if 0 ≤ i then (Polynomial.C (1 : H)).coeff i.toNat else 0) =
        fun i : ℤ => if i = 0 then (1 : H) else 0 := by
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        simp
      · by_cases hipos : 0 ≤ i
        · have htn : i.toNat ≠ 0 := by omega
          rw [ite_eq_left hipos, ite_eq_right hi0, Polynomial.coeff_C, ite_eq_right htn]
        · rw [ite_eq_right hipos, ite_eq_right hi0]
    rwa [hEq1, hEq2] at hp
  exact borelLoopExpansionAtInfinity_eq_of_same (Y := F) (R := ℂ) hf0 h1

/-- Full all-`k` version of `masterFourierImages_center_leading`: without any bound on `k`,
if the center restriction of `f 0 m` is `φ * λ^n`, then `cz j (0, k) m z` equals the `(k, z)`
coefficient of `masterCenterChernGaussian ... j (HahnSeries.single (-n) (LaurentPolynomial.C φ))`. -/
theorem masterFourierImages_center_zero_all
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {M : Type} :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    ∀ (f : effectiveNumericalCurveClasses (W[X.over,I]).hom → M →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ)
      (bx : N₁[X.over] × (Fin 3 → ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : N₁[X.over] × (Fin 3 → ℤ) → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
      (cz : Fin (r - 1) → (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint Z[X.over,I]) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      ∀ (m : M) (φ : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ) (n : ℕ),
        (masterBorelRestrictionHom X.over I g (f 0 m)).2.1 =
          embedOrdinaryToLocalized (ComplexPoint Z[X.over,I]) φ *
            localizedLambda (ComplexPoint Z[X.over,I]) ^ n →
        ∀ (j : Fin (r - 1)) (k z : ℤ),
          cz j (0, k) m z =
            ((masterCenterChernGaussian X I r hr codimension j
              (HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.C φ))).coeff k).coeff z := by
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro f bx bt cz hImg m φ n hφ j k z
  classical
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  let coord : effectiveNumericalCurveClasses (W[X.over,I]).hom → N₁[X.over] × (Fin 3 → ℤ) :=
    fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  have hcoord0 : coord 0 = 0 := by
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I 0) = 0
    rw [map_zero, map_zero]
  have hcoordinj : ∀ d, coord d = 0 → d = 0 := by
    intro d hd
    refine Subtype.ext ((masterBlowupCurveEquiv X.over I).injective ?_)
    refine HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
      codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ?_
    exact hd.trans hcoord0.symm
  rw [masterFourierImages_def X I r hr codimension g M] at hImg
  obtain ⟨-, -, -, -, series, hser, hcz⟩ := hImg
  have hs : series 0 m = HahnSeries.single (-(n : ℤ)) (LaurentPolynomial.C φ) :=
    centerInverseLambdaExpansion_unique (ComplexPoint Z[X.over,I]) _ _ _ (hser 0 m)
      (by rw [hφ]; exact centerInverseLambdaExpansion_monomial (ComplexPoint Z[X.over,I]) φ n)
  refine (hcz j (0, k) m z).2.trans ?_
  refine (finsum_eq_single _ 0 fun d hd => ite_eq_right fun h => hd (hcoordinj d h)).trans ?_
  refine (ite_eq_left hcoord0).trans ?_
  rw [hs]
  rfl

end HodgeAtoms
