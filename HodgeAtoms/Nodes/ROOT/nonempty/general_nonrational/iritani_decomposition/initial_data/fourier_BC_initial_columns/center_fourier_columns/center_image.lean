module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian.api
import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.leading_term
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective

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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

private theorem coeff_smul_C {A : Type*} [Ring A] [Algebra ℂ A] (c : ℂ) (a : A) (z : ℤ) :
    (c • (LaurentPolynomial.C a : LaurentPolynomial A)).coeff z = if z = 0 then c • a else 0 := by
  rw [← LaurentPolynomial.single_eq_C]
  by_cases h : z = 0
  · subst h
    simp [AddMonoidAlgebra.coeff_single]
  · simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, h, Ne.symm h]

/-- If the restriction to the center of the slice at curve class zero is an ordinary class `φ` times
`λ ^ n`, the center Fourier image over the zero exponent has no powers of `q ^ (-1 / (r - 1))` below
`-n`, and its coefficient there is `lambdaPhase r j ^ n • φ`, in loop degree zero. -/
@[blueprint "master_fourier_images_center_leading"]
theorem masterFourierImages_center_leading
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
        ∀ (j : Fin (r - 1)) (k : ℤ), k ≤ -(n : ℤ) → ∀ z : ℤ,
          cz j (0, k) m z =
            if k = -(n : ℤ) ∧ z = 0 then lambdaPhase r j.val ^ n • φ else 0 := by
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
  intro f bx bt cz hImg m φ n hφ j k hk z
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
  have hf : ∀ k' < -(n : ℤ), (series 0 m).coeff k' = 0 := fun k' hk' => by
    rw [hs, HahnSeries.coeff_single_of_ne hk'.ne]
  have hl : (∀ k' < -(n : ℤ),
        (masterCenterChernGaussian X I r hr codimension j (series 0 m)).coeff k' = 0) ∧
      (masterCenterChernGaussian X I r hr codimension j (series 0 m)).coeff (-(n : ℤ)) =
        lambdaPhase r j.val ^ n • (series 0 m).coeff (-(n : ℤ)) :=
    ⟨fun k' hk' => (congrArg (fun s => s.coeff k')
        (masterCenterChernGaussian_def X I r hr codimension j (series 0 m))).trans
        ((cohomologicalCenterChernGaussian_leading_term
          (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)
          r hr j _ n (series 0 m) hf).1 k' hk'),
      (congrArg (fun s => s.coeff (-(n : ℤ)))
        (masterCenterChernGaussian_def X I r hr codimension j (series 0 m))).trans
        (cohomologicalCenterChernGaussian_leading_term
          (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)
          r hr j _ n (series 0 m) hf).2⟩
  refine (hcz j (0, k) m z).2.trans ?_
  refine (finsum_eq_single _ 0 fun d hd => ite_eq_right fun h => hd (hcoordinj d h)).trans ?_
  refine (ite_eq_left hcoord0).trans ?_
  rcases hk.lt_or_eq with hlt | rfl
  · rw [ite_eq_right fun h => hlt.ne h.1]
    exact (congrArg (fun p => p.coeff z) (hl.1 k hlt)).trans rfl
  · refine (congrArg (fun p => p.coeff z) hl.2).trans ?_
    rw [hs, HahnSeries.coeff_single_same]
    refine (coeff_smul_C _ φ z).trans ?_
    simp only [true_and]

end HodgeAtoms
