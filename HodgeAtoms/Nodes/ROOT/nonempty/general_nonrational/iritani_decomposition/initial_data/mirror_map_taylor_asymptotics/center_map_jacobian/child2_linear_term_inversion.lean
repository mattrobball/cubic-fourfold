module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_center_gaussian_leading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.center

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Linear-term inversion on the center branch. Let `cz j` be outputs of the ordinary
Fourier solution value on `Z` for the center primary and regular factors of `P`, with
Novikov exponent map the center Novikov exponent map
`(masterFourierNovikovExponents X I r hr codimension g).2.2` (named `centerEx` below, the
center exponent map used in `GeometricFourierUnitFactorization`) and with complex scalar
character `d ↦ Complex.exp (hScalar r j.val * ((centerEx d).2 : ℂ))`, i.e.
`exp(⟨h_j, d⟩)` for `h_j ∈ H²(Z; ℂ)` from `fourierInitialConstants`: the second component
`(centerEx d).2 = ρ·d` is the integer pairing of the effective numerical curve class `d`
on `Z` with `ρ = c₁(N_{Z/X})`, so `⟨h_j, d⟩ = hScalar r j.val * (ρ·d)` as a complex number,
not the cohomology class `exp(t • h_j)`. For a finite-slice center class `c_{l,m}` written in the frame `b`
(each frame coordinate a polynomial in `λ`, read by its coefficients at `λ^n`), at master
exponent `0` and every `w`-exponent `k < -l`, the combination of the singleton bulk
coefficients `(P.center j).primary (0, k) (single (i, n) 1)` equals the same combination
of the output coefficients `cz j (0, k) (single (i, n) 1)` at loop exponent `z = -1`.
The term linear in the primary factor is the degree-`0`, one-insertion term of the
fundamental solution at `z`-power `1` applied to the regular factor `1` (cup product with
`1`); every other raw term of the solution value cancels in this range. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_linear_term_inversion"]
theorem centerMapJacobian_child2_linearTermInversion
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
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let Z := (masterCenterNormalData X I r hr codimension).1
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let centerEx := ex.2.2
    let Λ := (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
        GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
        ∀ (cz : Fin (r - 1) → (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          (∀ j, OrdinaryFourierSolutionValue Z (bulk degree) centerEx
            (fun d => Complex.exp (hScalar r j.val * ((centerEx d).2 : ℂ)))
            (P.center j).primary (P.center j).regular (cz j)) →
          ∀ (j : Fin (r - 1)) (q : ℕ) (l : Fin (r - 1)) (m : ιZ q) (k : ℤ), k < -(l.val : ℤ) →
            ((b.repr (slice.1 (Sum.inr ⟨q, l, m⟩)).val).sum fun i p =>
              p.sum fun n a => a • (P.center j).primary (0, k) (Finsupp.single (i, n) 1)) =
            ((b.repr (slice.1 (Sum.inr ⟨q, l, m⟩)).val).sum fun i p =>
              p.sum fun n a => a • cz j (0, k) (Finsupp.single (i, n) 1) (-1)) := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  intro F A H J bulk slice Z ex centerEx Λ b one degree hb1 hbdeg P hP cz hC j q l m k hk
  refine centerFactor_linearInversion X I r hr codimension g N b one degree P hP j
    (b.repr (slice.1 (Sum.inr ⟨q, l, m⟩)).val) (-((l.val : ℤ) + 1)) ?_ (cz j) (hC j) k (by omega)
  intro f hD
  obtain ⟨s, hs, hs0, -⟩ :=
    centerMapJacobian_child2_centerGaussianLeading X I r hr codimension g h bX bZ hUnitX hUnitZ N
      b one degree hb1 hbdeg f hD j q l m
  exact ⟨s, hs, hs0⟩

end HodgeAtoms
