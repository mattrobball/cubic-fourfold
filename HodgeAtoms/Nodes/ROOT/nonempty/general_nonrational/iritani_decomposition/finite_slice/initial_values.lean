module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_initial_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Data.Sum.Interval
public import Mathlib.Order.Sum.Lattice
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.finite_slice_base_map.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_center_map.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.base_map_taylor.origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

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

/-- The initial values of the composed finite-slice mirror maps at
`Q_W = τ̃ = 0`, for every actual blowup datum of `master_data` with `r ≥ 2`
and every geometric master Fourier parameter family `P` with
`GeometricFourierUnitFactorization ... P`, with
`maps := finiteSliceNormalizedSeries ... P hP bXt ω` the sealed normalized
series (`maps.1` is `T`, `maps.2.1` is `t`, `maps.2.2 j` is `η_j`, in the
native Novikov/Laurent ring `R` over the actual curve monoid `D`).

`V : K → R` is the unique formal inverse of `formal_inverse`, stated
coefficientwise as in `composed_mirror_maps.child1`: substituting `V` into
`T` and `T` into `V` both give the coordinate series. At `Q_W = τ̃ = 0`
(the zero Novikov exponent and zero monomial), `V(0) = 0`: the constant
coefficient of every `V α` vanishes. Hence substitution in any matrix
`Ψbar` over `R` (the entries of `Ψ̄`, which is supplied existentially by
`infinite_decomposition` and `restricted_isometry`, not by a definition)
has the same origin coefficient as `Ψbar` itself: this is the clause
`Ψ_H = Ψ̄|_{Q_W=ϑ=0}`, stated entrywise for every such matrix.

The composed base map `τ = t(V(τ̃))` at the origin is
`𝔮⁻¹[Z] + O(𝔮⁻²)`: in the Laurent variable `w = 𝔮^(-1/(r-1))` the
coefficient of `w^(r-1)` is the `bX`-component of `zClass`, the class of
the center pinned by `IritaniBlowupInitialClasses`, and every coefficient
of `w^k` with `k < 2(r-1)`, `k ≠ r-1`, vanishes. The composed center maps
`ς_j = η_j(V(τ̃))` at the origin are
`−(r−1)λ_j·1 + h_j + O(𝔮^(-1/(r-1)))` for every `0 ≤ j ≤ r−2`: the
coefficient of `w^(-1)` is `−(r−1)·lambdaPhase r j` times the unit
component in `bZ` (transported along the center identification exactly as
in `finiteSliceNormalizedSeries_coeff`), the coefficient of `w⁰` is the
`bZ`-component of `h_j`, where `h_j` is the third component of
`fourierInitialConstants` (the `hScalar r j • ρ` class) transported along
the center identification exactly as in `finiteSliceCenterMap`, and every
coefficient of `w^k` with `k ≤ −2` vanishes; the `O(𝔮^(-1/(r-1)))`
remainder is the arbitrary coefficients at `k ≥ 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.initial_values"]
theorem finiteSliceInitialValues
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
    let data := masterCenterNormalData X I r hr codimension
    letI : SmoothOfRelativeDimension data.2.2.1 (Z[X.over,I]).hom :=
      data.2.2.2.1
    letI : T2Space (ComplexPoint Z[X.over,I]) :=
      data.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) :=
      data.2.2.2.2.2.2.2.2.2.1
    ∃ zClass : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ,
      IritaniBlowupInitialClasses X I r hr codimension g h bX bZ
        (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
        (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
        zClass ∧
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
          ∃! V : K → R,
            (∀ α, NovikovSuperSubstitution parity energy V (maps.1 α)
                (TauCeti.NovikovSeries.single (0 : D)
                  (TauCeti.SuperMvPowerSeries.X parity
                    (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) α)) ∧
              NovikovSuperSubstitution parity energy maps.1 (V α)
                (TauCeti.NovikovSeries.single (0 : D)
                  (TauCeti.SuperMvPowerSeries.X parity
                    (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) α))) ∧
            (∀ α, ((V α).coeff 0).coeff 0 = 0) ∧
            (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
              (PsiBar : Matrix m n R), ∃ PsiH : Matrix m n R,
                (∀ a b, NovikovSuperSubstitution parity energy V (PsiBar a b) (PsiH a b)) ∧
                ∀ a b, ((PsiH a b).coeff 0).coeff 0 =
                  ((PsiBar a b).coeff 0).coeff 0) ∧
            (∀ i, ∃ out : R,
              NovikovSuperSubstitution parity energy V (maps.2.1 i) out ∧
              (((out.coeff 0).coeff 0).coeff (((r - 1 : ℕ) : ℤ)) =
                (bX i.1).repr (zClass i.1) i.2) ∧
              ∀ k : ℤ, k < 2 * (((r - 1 : ℕ) : ℤ)) →
                k ≠ (((r - 1 : ℕ) : ℤ)) →
                (((out.coeff 0).coeff 0).coeff k) = 0) ∧
            ∀ j (i : Σ q, ιZ q), ∃ out : R,
              NovikovSuperSubstitution parity energy V (maps.2.2 j i) out ∧
              let constants :=
                Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.fourierInitialConstants
                  X.over I data.2.2.1 r j.val hr data.2.2.2.2.1 data.2.2.2.2.2.1
               let hjC : OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ :=
                 DirectSum.lof ℂ ℕ (fun q => Hℂ (TopCat.of (ComplexPoint data.1.over)) q) 2
                   ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                     (M := ModuleCat.of ℂ ℂ)
                     (TopCat.ofHom (Point.continuousMap data.2.1.hom)) 2).hom constants.2.2)
               ((((out.coeff 0).coeff 0).coeff (-1)) =
                 -(((r - 1 : ℕ) : ℂ) *
                   Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase r j.val) *
                   (bZ i.1).repr
                     ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                       (M := ModuleCat.of ℂ ℂ)
                       (TopCat.ofHom (Point.continuousMap data.2.1.inv)) i.1).hom
                       ((1 : OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ) i.1)) i.2) ∧
                ((((out.coeff 0).coeff 0).coeff 0) =
                  (bZ i.1).repr
                    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                      (M := ModuleCat.of ℂ ℂ)
                      (TopCat.ofHom (Point.continuousMap data.2.1.inv)) i.1).hom
                      (hjC i.1)) i.2) ∧
                ∀ k : ℤ, k ≤ -2 → (((out.coeff 0).coeff 0).coeff k) = 0 := by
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
  intro F A H J bulk data
  letI : SmoothOfRelativeDimension data.2.2.1 (Z[X.over,I]).hom := data.2.2.2.1
  letI : T2Space (ComplexPoint Z[X.over,I]) := data.2.2.2.2.2.2.2.2.1
  letI : SecondCountableTopology (ComplexPoint Z[X.over,I]) := data.2.2.2.2.2.2.2.2.2.1
  obtain ⟨zClass, hz⟩ := iritaniBlowupInitialClasses_exists X I r hr codimension g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
  refine ⟨zClass, hz, ?_⟩
  intro b one degree hb1 hbdeg P hP K bXt hbXt ω lattice D energy parity R maps
  obtain ⟨-, V, hV, huniq, hV0, hex, -⟩ := finiteSliceNormalizedSeries_blowup_inverse
    X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt hbXt ω
  have hen := (masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ω).1
  have hor {f out : R} (h1 : NovikovSuperSubstitution parity energy V f out) :
      (out.coeff 0).coeff 0 = (f.coeff 0).coeff 0 := novikovSuperSubstitution_origin hen hV0 h1
  refine ⟨V, ⟨hV, hV0, ?_, ?_, ?_⟩, fun V' hV' => huniq V' fun α => (hV'.1 α).2⟩
  · intro m n _ _ _ _ PsiBar
    choose PsiH hPsi using fun a b => hex (PsiBar a b)
    exact ⟨PsiH, hPsi, fun a b => hor (hPsi a b)⟩
  · intro i
    obtain ⟨out, hout⟩ := hex (maps.2.1 i)
    have hr1 : (0 : ℤ) < ((r - 1 : ℕ) : ℤ) := by omega
    have hexp (k : ℤ) : (0 : D).val + (k / ((r - 1 : ℕ) : ℤ)) • (0, ![0, -1, 1]) =
        (-(k / ((r - 1 : ℕ) : ℤ))) • grading_and_scalar_roots.qExponent _ := by
      rw [neg_smul, ← smul_neg]
      refine (zero_add _).trans (congrArg _ (Prod.ext neg_zero.symm (funext fun i => ?_)))
      fin_cases i <;> rfl
    have hc (k : ℤ) : (((maps.2.1 i).coeff 0).coeff 0).coeff k = if ((r - 1 : ℕ) : ℤ) ∣ k then
        (bX i.1).repr ((P.source.primary ((-(k / ((r - 1 : ℕ) : ℤ))) •
          grading_and_scalar_roots.qExponent _) 0) i.1) i.2 else 0 := by
      rw [← hexp k]
      refine ((finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
        hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).2.1 i 0 0 k).trans ?_
      rw [finiteSliceBaseMap_apply, finiteSliceRestrictionCoefficient_zero]
    have horig (k : ℤ) (hk : k ≤ 1) := baseMapTaylor_origin X I r hr codimension g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _)) N zClass hz
      b one degree hb1 hbdeg P hP k hk
    refine ⟨out, hout, ?_, fun k hk hk1 => ?_⟩
    · rw [hor hout, hc, ite_eq_left (dvd_refl _), Int.ediv_self hr1.ne']
      exact congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ =>
        (bX i.1).repr (x i.1) i.2) ((horig 1 le_rfl).trans (ite_eq_left rfl))
    · rw [hor hout, hc]
      by_cases hd : ((r - 1 : ℕ) : ℤ) ∣ k
      · rw [ite_eq_left hd]
        have hkm := Int.ediv_mul_cancel hd
        have hm : k / ((r - 1 : ℕ) : ℤ) ≤ 0 := by
          by_contra hc0
          rcases eq_or_lt_of_le (show 1 ≤ k / ((r - 1 : ℕ) : ℤ) by omega) with h1 | h1
          · rw [← h1, one_mul] at hkm
            exact hk1 hkm.symm
          · have h2 : 2 * ((r - 1 : ℕ) : ℤ) ≤ k / ((r - 1 : ℕ) : ℤ) * ((r - 1 : ℕ) : ℤ) :=
              mul_le_mul_of_nonneg_right h1 hr1.le
            rw [hkm] at h2
            exact absurd hk h2.not_gt
        refine (congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ =>
          (bX i.1).repr (x i.1) i.2) ((horig _ (by omega)).trans (ite_eq_right (by omega)))).trans ?_
        exact (congrArg (fun x => x i.2) (map_zero (bX i.1).repr)).trans rfl
      · rw [ite_eq_right hd]
  · intro j i
    obtain ⟨out, hout⟩ := hex (maps.2.2 j i)
    refine ⟨out, hout, ?_⟩
    intro constants hjC
    let φ := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap data.2.1.inv)) i.1).hom
    let c : ℂ := ((r - 1 : ℕ) : ℂ) *
      Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase r j.val
    have hc (k : ℤ) (hk : k ≤ 0) : (((maps.2.2 j i).coeff 0).coeff 0).coeff k =
        (bZ i.1).repr (φ (((if k = 0 then hjC else 0) - (if k = -1 then
          c • (1 : OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ) else 0)) i.1)) i.2 := by
      refine ((finiteSliceNormalizedSeries_coeff X I r hr codimension g h bX bZ
        hUnitX hUnitZ N b one degree hb1 hbdeg P hP bXt ω).2.2 j i 0 0 k).trans ?_
      rw [finiteSliceCenterMap_def]
      dsimp only
      refine congrArg (fun x : OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ =>
        (bZ i.1).repr (φ (x i.1)) i.2) ?_
      have h0 : (P.center j).primary (0, k) 0 = 0 :=
        GeometricFourierUnitFactorization.center_primary_eq_zero_of_nonpos X I r hr codimension g
          { basis := b, degree := degree, homogeneous := hbdeg } one P hP j k hk
      refine congrArg₂ (· - ·) ((congrArg₂ (· + ·)
        ((finiteSliceRestrictionCoefficient_zero _ _ _).trans h0) ?_).trans (zero_add _)) ?_
      · by_cases hk0 : k = 0
        · rw [ite_eq_left ⟨rfl, hk0, rfl⟩, ite_eq_left hk0]
        · rw [ite_eq_right fun h1 => hk0 h1.2.1, ite_eq_right hk0]
      · by_cases hk0 : k = -1
        · rw [ite_eq_left ⟨rfl, hk0, rfl⟩, ite_eq_left hk0]
        · rw [ite_eq_right fun h1 => hk0 h1.2.1, ite_eq_right hk0]
    refine ⟨?_, ?_, fun k hk => ?_⟩
    · rw [hor hout, hc (-1) (by omega), ite_eq_right (by omega), ite_eq_left rfl, zero_sub]
      have hneg : ∀ (c : ℂ) (x : OrdinaryCohomologyRing (ComplexPoint data.1.over) ℂ),
          (-(c • x)) i.1 = -(c • x i.1) := fun _ _ => rfl
      refine (congrArg (fun x => (bZ i.1).repr (φ x) i.2) (hneg _ _)).trans ?_
      rw [map_neg, map_neg, map_smul, map_smul, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
        neg_mul]
    · rw [hor hout, hc 0 le_rfl, ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
    · rw [hor hout, hc k (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      refine (congrArg (fun x => (bZ i.1).repr x i.2) (map_zero φ)).trans ?_
      exact (congrArg (fun x => x i.2) (map_zero (bZ i.1).repr)).trans rfl

end HodgeAtoms
