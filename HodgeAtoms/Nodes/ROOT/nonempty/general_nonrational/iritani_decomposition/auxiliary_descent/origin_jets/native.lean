module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.mirror_conclusion
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.api
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Native (non-completed) origin coefficients of the finite-slice outputs. For the geometric
Fourier telescope (bases, the Polynomial frame, the Fourier parameter with the geometric unit
factorization, the Kirwan basis, and the ample class `ω`), let `V` be the positive-energy
two-sided substitution inverse of the blowup component of the normalized Fourier series,
`τ = fourier.2.1 ∘ V` the composite with the base map and `ς j = fourier.2.2 j ∘ V` the composite
with the center maps. With `degK` the slice degrees, `dRow` the cohomology degrees,
`kcol = Sum.elim 0 (fun e => -1 * ((e.2.1.val : ℤ) + 1))` the column floor (zero on base
columns, `-(l+1)` on exceptional columns) and `row = Sum.elim τ (fun e => ς e.2.1 ⟨e.1, e.2.2⟩)`,
the conclusions are: (i) a nonzero coefficient of `row a` at curve class zero and a single
bulk monomial satisfies `2 * k = dRow a - degK β`; (ii) coefficients vanish below the column
floor; (iii) the matrix of the coefficients at the floors is a unit; (iv) `τ` vanishes at the
origin at Laurent exponents `k < r - 1`; (v) at a unit index `m` of `Z`, `ς j m` vanishes at
the origin except at `k = -1`, where it equals `-(r - 1) * λⱼ`. -/
theorem iritaniNativeOriginCoefficients
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Center[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Center[X.over,I])))
    (N : ℕ)
    [instK : Fintype ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [orderK : LinearOrder ((Σ q, ιX q) ⊕ (Σ q, Fin (r - 1) × ιZ q))]
    [instHX : Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)] :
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
        (hbXt : ∀ α, bXt α =
          finiteSliceKirwanClasses X I r hr codimension g h bX bZ hUnitX hUnitZ α) →
        ∀ (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp),
        let lattice := equivariantCurveLattice ℂ X.over I r hr codimension _ g
        let D := lattice.2.1.1
        let energy : D →+ ℝ := masterEffectiveEnergy X.over I r hr codimension g
          (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
        let parity : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
        let R := TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) D energy
        let fourier := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ hUnitX hUnitZ N
          b one degree hb1 hbdeg P hP bXt ω
        let degK : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
          (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
        let dRow : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
          (fun e : Σ q, Fin (r - 1) × ιZ q => (e.1 : ℤ))
        let kcol : K → ℤ := Sum.elim (fun _ : Σ q, ιX q => (0 : ℤ))
          (fun e : Σ q, Fin (r - 1) × ιZ q => -1 * ((e.2.1.val : ℤ) + 1))
        ∀ (V : K → R) (τ : (Σ q, ιX q) → R) (ς : Fin (r - 1) → (Σ q, ιZ q) → R),
        (∀ i, ((V i).coeff 0).coeff 0 = 0) →
        (∀ i, NovikovSuperSubstitution parity energy V (fourier.1 i)
              (TauCeti.NovikovSeries.single 0
                (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)) ∧
            NovikovSuperSubstitution parity energy fourier.1 (V i)
              (TauCeti.NovikovSeries.single 0
                (TauCeti.SuperMvPowerSeries.X parity
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i))) →
        (∀ i, NovikovSuperSubstitution parity energy V (fourier.2.1 i) (τ i)) →
        (∀ j i, NovikovSuperSubstitution parity energy V (fourier.2.2 j i) (ς j i)) →
        let row : K → R := Sum.elim τ (fun e => ς e.2.1 ⟨e.1, e.2.2⟩)
        (∀ a β k, (((row a).coeff 0).coeff (Finsupp.single β 1)).coeff k ≠ 0 →
            2 * k = dRow a - degK β) ∧
        (∀ a β k, k < kcol β →
            (((row a).coeff 0).coeff (Finsupp.single β 1)).coeff k = 0) ∧
        IsUnit (Matrix.of fun a β =>
            (((row a).coeff 0).coeff (Finsupp.single β 1)).coeff (kcol β)) ∧
        (∀ (i : Σ q, ιX q) (k : ℤ),
            k < (r : ℤ) - 1 → (((τ i).coeff 0).coeff 0).coeff k = 0) ∧
        (∀ (m : Σ q, ιZ q), (∃ hi : m.1 = 0,
            bZ 0 (hi ▸ m.2) = TopCat.singularCohomologyZeroOne (k := ℂ)
              (TopCat.of (ComplexPoint Center[X.over,I]))) →
          ∀ (j : Fin (r - 1)) (k : ℤ), (((ς j m).coeff 0).coeff 0).coeff k =
            if k = -1 then -(((r - 1 : ℕ) : ℂ)) * lambdaPhase r j.val else 0) := by
  classical
  intro F A H J bulk b one degree hb1 hbdeg P hP K bXt hbXt ω lattice D energy parity R fourier degK dRow kcol V τ ς hV0 hgen hτ hς row
  -- Apply the mirror-map part of the finite slice to this telescope.
  have h1 :=
    iritaniFiniteSlice_mirrorConclusion X I r hr codimension g h bX bZ hUnitX hUnitZ N b one degree hb1 hbdeg P hP
      bXt hbXt ω
  -- The uniqueness clause for the inverse family from the normalization lemma.
  obtain ⟨-, Vfin, -, huniq, -, -, -, -⟩ :=
    finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ hUnitX hUnitZ N b
      one degree hb1 hbdeg P hP bXt hbXt ω
  -- Open the conclusion of the finite slice once (the api projection of the sealed body).
  obtain ⟨V', τ', ς', hAdm', hτsub', hςsub', hτhom, hςhom, hτ0, hunitv, hτinl1, hτinl2, hςinl1,
    hςinl2, hJunit⟩ := iritaniFiniteSliceConclusion_project h1
  -- Identify the families.
  have hAdmis := (isAdmissibleCoordinateInverse_iff parity energy fourier.1 V').mp hAdm'
  have huniqCall : V = Vfin := huniq V (fun i => (hgen i).2)
  have huniq' : V' = Vfin := huniq V' (fun i => (hAdmis i).2.2)
  have hVV : V = V' := (huniq'.trans huniqCall.symm).symm
  subst hVV
  have hττ : ∀ i, τ' i = τ i := fun i =>
    NovikovSuperSubstitution_unique_output parity energy V (fourier.2.1 i) (τ' i) (τ i)
      (hτsub' i) (hτ i)
  have hςς : ∀ j i, ς' j i = ς j i := fun j i =>
    NovikovSuperSubstitution_unique_output parity energy V (fourier.2.2 j i) (ς' j i) (ς j i)
      (hςsub' j i) (hς j i)
  have hττF : τ' = τ := funext hττ
  have hςςF : ς' = ς := funext fun j => funext (hςς j)
  simp_rw [hττF] at hτhom hτ0 hτinl1 hτinl2 hJunit
  simp_rw [hςςF] at hςhom hunitv hςinl1 hςinl2 hJunit
  have hlat : lattice.1.2.2.2 (0 : D).val = 0 := map_zero _
  -- The five conclusions.
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a β k hne
    rcases a with i | e
    · show 2 * k = (i.1 : ℤ) - Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
        (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) β
      have h := hτhom i 0 (Finsupp.single β 1) k hne
      rw [Finsupp.sum_single_index (by simp), hlat] at h
      simp only [Nat.cast_one, one_mul, Sum.elim_inl] at h
      omega
    · show 2 * k = (e.1 : ℤ) - Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
        (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2) β
      have h := hςhom e.2.1 (⟨e.1, e.2.2⟩ : Σ q, ιZ q) 0 (Finsupp.single β 1) k hne
      rw [Finsupp.sum_single_index (by simp), hlat] at h
      simp only [Nat.cast_one, one_mul] at h
      rw [show (⟨e.1, e.2.2⟩ : Σ q, ιZ q).1 = e.1 from rfl] at h
      omega
  · intro a β k hk
    have hk' : k < (r : ℤ) - 1 := by
      have h2 : k < (0 : ℤ) := by
        rcases β with j | e'
        · exact hk
        · have h2 : k < -1 * ((e'.2.1.val : ℤ) + 1) := hk
          omega
      omega
    rcases a with i | e
    · rcases β with j | e'
      · have h0 : k < 0 := hk
        exact hτinl1 i j k (Or.inl h0)
      · exact hτinl2 i e' k hk'
    · rcases β with j | e'
      · have h0 : k < 0 := hk
        exact hςinl1 e j k (Or.inl h0)
      · have hkE : k < -1 * ((e'.2.1.val : ℤ) + 1) := hk
        exact hςinl2 e e' k hkE
  · let Mlit : Matrix K K ℂ := Matrix.of fun a β =>
        ((((Sum.elim τ fun e : Σ q, Fin (r - 1) × ιZ q => ς e.2.1 ⟨e.1, e.2.2⟩) a).coeff 0).coeff
          (Finsupp.single β 1)).coeff (Sum.elim (fun _ : Σ q, ιX q => (0 : ℤ))
            (fun e : Σ q, Fin (r - 1) × ιZ q => -1 * ((e.2.1.val : ℤ) + 1)) β)
    have hd : ∀ (d₁ d₂ : DecidableEq K), d₁ = d₂ :=
      fun d₁ d₂ => funext fun a => funext fun b => Subsingleton.elim _ _
    have hsem : ∀ (d₁ d₂ : DecidableEq K),
        @Semiring.toMonoid _ (@Matrix.semiring K ℂ Complex.instSemiring instK d₁) =
        @Semiring.toMonoid _ (@Matrix.semiring K ℂ Complex.instSemiring instK d₂) := by
      intro d₁ d₂
      rw [hd d₁ d₂]
    refine Eq.mpr ?_ hJunit
    exact congrArg (fun s => @IsUnit (Matrix K K ℂ) s Mlit) (hsem _ _)
  · exact hτ0
  · intro m hm j k
    by_cases hk : k = -1
    · subst hk
      rw [ite_eq_left rfl]
      exact hunitv j m hm
    · rw [ite_eq_right hk]
      by_contra hne
      have h := hςhom j m 0 0 k hne
      rw [show (0 : K →₀ ℕ).sum (fun α m => (m : ℤ) * (2 - degK α)) = 0 from by simp,
        hlat] at h
      obtain ⟨hi, -⟩ := hm
      rw [hi] at h
      omega

end HodgeAtoms

