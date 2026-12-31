module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_cz_gaussian_linear
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The center images `cz` of `MasterFourierImages` at master exponent `0`, read through
complex linear combinations of singleton bulk monomials: there is a family of expansions
at inverse `λ = 0` of the center restrictions of the dressed coefficients such that, for
every finitely supported family `w` of complex polynomials indexed by the frame, the
combination (coefficients of `w i` at `λ^n`) of the `cz j` coefficients at
`((0, k), single (i, n) 1, z)` is the coefficient at `w`-exponent `k` and loop exponent `z`
of the center Chern Gaussian of the same combination of the degree-`0` expansions.
Route: take the expansions of the center clause; at lattice exponent `0` only the zero
curve class contributes (the lattice coordinate is injective on effective classes), and
the Gaussian is additive and complex linear (it is evaluated in a square-zero extension). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_cz_gaussian"]
theorem centerMapJacobian_child2_czGaussian
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let J := Fin N ×ₗ ℕ
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    ∀ f bx bt cz, MasterFourierImages X I r hr codimension g (J →₀ ℕ) f bx bt cz →
      ∃ series : _ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
        (∀ d mu, CenterInverseLambdaExpansion FZ
          (masterBorelRestrictionHom X.over I g (f d mu)).2.1 (series d mu)) ∧
        ∀ (w : Fin N →₀ Polynomial ℂ) (j : Fin (r - 1)) (k z : ℤ),
          (w.sum fun i p => p.sum fun n a => a • cz j (0, k) (Finsupp.single (i, n) 1) z) =
            ((masterCenterChernGaussian X I r hr codimension j
              (w.sum fun i p => p.sum fun n a =>
                a • series 0 (Finsupp.single (i, n) 1))).coeff k).coeff z := by
  intro J FZ f bx bt cz hImg
  have : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  have hcoord0 : coord 0 = 0 := by
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val) = 0
    rw [AddSubmonoid.coe_zero, map_zero, map_zero]
  have hcoord_inj : Function.Injective coord := by
    intro d₁ d₂ heq
    have h1 := BlowupCoefficientRings.blowupCurveCoordinate_injective
      ℂ X.over I r hr codimension _ g heq
    exact Subtype.ext ((masterBlowupCurveEquiv X.over I).injective h1)
  rw [masterFourierImages_def] at hImg
  obtain ⟨_exceptional, _hexc, _hbx, _hbt, series, hExp, hcz⟩ := hImg
  refine ⟨series, ⟨hExp, ?_⟩⟩
  intro w j k z
  have hcz0 : ∀ (m : J →₀ ℕ),
      cz j (0, k) m z =
        ((masterCenterChernGaussian X I r hr codimension j (series 0 m)).coeff k).coeff z := by
    intro m
    obtain ⟨_, hsum⟩ := hcz j (0, k) m z
    rw [hsum]
    refine (finsum_eq_single _ (0 : D) ?_).trans ?_
    · intro d hd
      dsimp only
      rw [ite_eq_right fun hcoord => hd (hcoord_inj (hcoord.trans hcoord0.symm))]
    · dsimp only
      rw [ite_eq_left hcoord0]
  simp_rw [hcz0]
  exact masterCenterChernGaussian_coeff_finsuppSum X I r hr codimension N j k z w
    (fun i n => series 0 (Finsupp.single (i, n) 1))

end HodgeAtoms
