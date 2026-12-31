module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Basic
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Hironaka.Algebra.Local.PowerSeriesRegular
public import Mathlib.RingTheory.PowerSeries.Ideal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- The coefficientwise specialization of the actual normalized blowup
mirror map `P.blowup.primary` at `Q_W = 0` retaining `𝔮` is a formal
power series in the finite-slice coordinates `ϑ` with coefficients in
`H*(X̃)[𝔮]`.  It is `MvPowerSeries J (Polynomial (OrdinaryCohomologyRing
(X̃) ℂ))`, and its `𝔮`-coefficient at `ϑ`-exponent `e` and `𝔮`-exponent
`n` is the `P.blowup.primary` coefficient at lattice point `n • qExponent`
(which has `Q_W`-component `0`) and `ϑ`-exponent `e`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child1"]
theorem blowupMapTaylor_child1
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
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
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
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
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∃ Tser : MvPowerSeries J (Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
          ∀ (e : J →₀ ℕ) (n : ℕ),
            (MvPowerSeries.coeff e Tser).coeff n = P.blowup.primary (((n : ℤ) • qExponent _)) e := by
  intro F A H J bulk Xt b one degree _ _ P _
  classical
  let deg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
  have hq : deg (qExponent _) = 2 * (r : ℤ) - 2 := by
    show 2 * degreeOnNumericalQuotient X.over.hom _ (0 :
        oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme,
          (oneCyclePairing X.over.hom L).ker))
      + 4 * (0 : ℤ) + 2 * (r : ℤ) * 1 + 2 * (-1) = 2 * (r : ℤ) - 2
    rw [map_zero]
    ring
  let wt (m : J →₀ ℕ) := m.sum fun j e => (e : ℤ) * bulk degree j
  let cap (m : J →₀ ℕ) := (2 - wt m).toNat
  have bound (m : J →₀ ℕ) (a : ℕ)
      (ha : P.blowup.primary ((a : ℤ) • qExponent _) m ≠ 0) :
      a ∈ Finset.range (cap m + 1) := by
    obtain ⟨n, hn⟩ : ∃ n, (P.blowup.primary ((a : ℤ) • qExponent _) m) n ≠ 0 := by
      by_contra! hall
      exact ha (DirectSum.ext hall)
    have he := P.blowup.primary_degree _ m n hn
    change (n : ℤ) + deg ((a : ℤ) • qExponent _) + wt m = 2 at he
    rw [map_zsmul, hq, smul_eq_mul] at he
    have hpos : 0 ≤ 2 * (r : ℤ) - 2 - 1 := by omega
    have ha' : (a : ℤ) ≤ 2 - wt m := by
      nlinarith [mul_nonneg (Int.natCast_nonneg a) hpos, Int.natCast_nonneg n]
    simpa [Finset.mem_range, Nat.lt_succ_iff, cap] using Int.toNat_le_toNat ha'
  refine ⟨fun m => Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (Finsupp.onFinset (Finset.range (cap m + 1)) _ (bound m))), ?_⟩
  intro m a
  rfl

end HodgeAtoms
