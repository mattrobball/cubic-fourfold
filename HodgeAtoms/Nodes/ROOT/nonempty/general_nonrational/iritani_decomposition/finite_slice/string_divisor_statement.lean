module

public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.actual_pullback_intertwining
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.equations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.admissible_series_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.blowup_cone_bulk_completion_eq

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

attribute [local irreducible] blowupCoefficientRings blowupTargetCompletion actualZBulkSeriesRing
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis

/-- The String/Divisor statement of the finite slice: the parameters `τ` of `X` and `ς_j` of the
center are admissible, so the quantum products and connections of `X` and of the center can be
evaluated at them.

Let `V` be the formal inverse of the normalized master map `T = mirror.1`, and let `uSeriesX`,
`uSeriesZ j` be the substitutions of `V` into `t = mirror.2.1` and `η_j = mirror.2.2 j`. Let `𝔸` be
the completed coefficient algebra for the standard model `masterDegenerationGeometryStandard g` and
the bulk degrees `dτ`. Then (`HasAdmissibleSeries`) there are elements `tX i`, `tZ j i` of `𝔸` in
the bulk coordinates `b_(τIndex α)` alone, whose coefficients are those of `uSeriesX i` and
`uSeriesZ j i` (no `z`, Laurent exponents scaled by `stride`), and these points are admissible:
* `∑_α basisT α ⊗ b_(τIndex α)` for `X̃`;
* `τ = ∑_i basisX i ⊗ tX i` for `X`;
* `ς_j = ∑_i basisZ i ⊗ tZ j i` for the center.

An admissible parameter writes each divisor coordinate as a constant `h` plus a topologically
nilpotent element `v`, and evaluates the structure constants of the quantum product as the limits
of the sums over curve classes `d` of `Q^d e^⟨h, d⟩ exp⟨v, d⟩` times the polynomial in the
remaining coordinates; the unit coordinate does not occur in them. This is the form given by the
String and Divisor equations, which are the last conjunct (`finiteSliceStringDivisorEquations`).
No value is asserted for a general element of the bulk power series ring of `X` or of the center:
the constant `h_j` in the divisor coordinates of `ς_j` makes such a substitution undefined. -/
def iritaniFiniteSliceStringDivisorStatement
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
    (N : ℕ)
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))] : Prop :=
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : Smooth X.over.hom := X.smooth
    letI : IsProjective X.over.hom := X.projective
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
        (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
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
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let Λ := NX × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let D := lat.2.1.1
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
    let IX := Σ q, ιX q
    let IZ := Σ q, ιZ q
    let K := IX ⊕ (Σ q, Fin (r - 1) × ιZ q)
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let columnDegree : K → ℕ
      | .inl i => i.1
      | .inr ⟨q, (l, _)⟩ => 2 * l.val + q + 2
    let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    (∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (hb1 : b one = 1) (hbdeg : ∀ i k, k ≠ degree i → (b i) k = 0)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
      (hP : GeometricFourierUnitFactorization X I r hr codimension g N b one degree P)
      (bXt : Module.Basis K ℂ (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ)),
      (∀ α, bXt α = finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ α) →
      ∀ (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
        (τIndex : K ↪ {n : ℕ // 0 < n}) (dτ : {n : ℕ // 0 < n} → ℕ),
      (∀ i, dτ (τIndex i) = columnDegree i) →
      let energy := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let VSeries := TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
        D energy
      let mirror := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
        b one degree hb1 hbdeg P hP bXt ω
      let generator (i : K) : VSeries :=
        TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X parity
          (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
      ∀ (V : K → VSeries),
        (∀ i k, (((V i).coeff 0).coeff 0).coeff k = 0) →
        (∀ i, NovikovSuperSubstitution parity energy V (mirror.1 i) (generator i)) →
        (∀ i, NovikovSuperSubstitution parity energy mirror.1 (V i) (generator i)) →
      ∀ (uSeriesX : IX → VSeries) (uSeriesZ : Fin (r - 1) → IZ → VSeries),
        (∀ i, NovikovSuperSubstitution parity energy V (mirror.2.1 i) (uSeriesX i)) →
        (∀ j i, NovikovSuperSubstitution parity energy V (mirror.2.2 j i) (uSeriesZ j i)) →
      let g₀ := masterDegenerationGeometryStandard g
      let D₀ := (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr codimension
        (standardProjectiveLineScalingAction S) g₀ ω dτ).1
      let basisX (i : IX) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n :=
        DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) q)) i.1
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint X.over)) i.1).inv.hom (bX i.1 i.2))
      let basisZ (i : IZ) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n :=
        DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) i.1
          ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ)
              (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2)))
      let basisT (k : K) : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Xt.over)) n :=
        DFinsupp.mapRange
          (fun q x => (cochainModelComparison ℂ (TopCat.of (ComplexPoint Xt.over)) q).inv.hom x)
          (fun _ => map_zero _) (bXt k)
      -- the coefficients of the series, as functions on the curve classes of the standard model
      ∀ (cX : IX → D₀ → (K →₀ ℕ) → ℤ → ℂ) (cZ : Fin (r - 1) → IZ → D₀ → (K →₀ ℕ) → ℤ → ℂ),
        (∀ i (β₀ : D₀) (β : D), (β₀ : Λ) = (β : Λ) → ∀ n k,
          cX i β₀ n k = (((uSeriesX i).coeff β).coeff n).coeff k) →
        (∀ j i (β₀ : D₀) (β : D), (β₀ : Λ) = (β : Λ) → ∀ n k,
          cZ j i β₀ n k = (((uSeriesZ j i).coeff β).coeff n).coeff k) →
        HasAdmissibleSeries X cn.1 I cn.2.1 r hr codimension g₀ ω cn.2.2.2.2.2.2.1
          ⟨cn.2.2.2.2.2.2.2.1⟩ dτ τIndex stride basisT basisX basisZ cX cZ) ∧
    finiteSliceStringDivisorEquations X cn.1 r hr

end HodgeAtoms
