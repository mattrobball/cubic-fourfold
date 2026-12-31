module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For the actual blowup and chosen normalized Fourier frame specify the descended coordinate family, regular comparison matrix and shifted block fundamental matrix. The coordinates come from the inverse master mirror substitution, the regular comparison from the finite-slice substitution in the quotient of the completed Fourier column matrices, and the two descendant blocks from the ordinary geometric solutions with the base and ramified center Novikov exponents. The center-unit translation is removed before evaluation and the constant divisor contributes its exponential curve character. Both blocks are multiplied on the left by the inverse of their origin matrix, with the coefficient of z to the power minus n given by the nth divided power of negative cup multiplication by the reduced origin (the base shift, or the center shift after the unit addition and divisor removal). -/
@[blueprint "iritani_reconstruction_input_series"]
def IritaniReconstructionInputSeries
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    (one : Fin N) (hOne : frame.basis one = 1)
    (hP : GeometricFourierUnitFactorization X I r hr codimension g N frame.basis one frame.degree P)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    (K → S₀) → Matrix K K R → Matrix K K R → Prop :=
    let K := Idx(ιX,ιZ,r)
    let IX := Σ d, ιX d
    let IZ := Σ d, ιZ d
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let uX := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uZ := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Z := cn.1
    let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ uX uZ N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
    let target := Sum.elim maps.2.1 (fun i : Σ d, Fin (r - 1) × ιZ d =>
      maps.2.2 i.2.1 ⟨i.1, i.2.2⟩)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let Wdeg := lat.2.1.1
    let eW := masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
    let stride : ℕ := if Even r then 1 else 2
    let gen (i : K) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    let emb (v : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) v)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    fun coords Ψ M =>
    ∃ curve : DX → Wdeg, (∀ d, (curve d).val = (d.val, 0)) ∧
    let f (i : K) := coords i - emb (((coords i).coeff 0).coeff 0)
    IsTranslatedSliceCoordinateFamily p e eW curve stride maps.1 target coords f ∧
    let S₀W := 𝒮(p,eW,LaurentSeries ℂ)
    let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
    let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    -- moving the bulk monomial `m` to the right of a class of degree `i`
    let sgn (m : K →₀ ℕ) (i : ℕ) : ℂ := (-1) ^ (TauCeti.oddDegree p m * i)
    -- Inversion and substitution take place over the full effective monoid `Wdeg`;
    -- the projection to the classes of `X` is the last step.
    (∃ A B C, ∃ (Aθ Φθ ΨW : Matrix K K RW) (Tθ Vθ : K → S₀W),
      IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ hUnitX hUnitZ frame P A B C ∧
      (∀ i d m k, (((Tθ i).coeff d).coeff m).coeff k =
        if (stride : ℤ) ∣ k then (((maps.1 i).coeff d).coeff m).coeff (k / stride) else 0) ∧
      IsAdmissibleCoordinateInverse p eW Tθ Vθ ∧
      (∀ i j d m k z, coefW (Aθ i j) d m k z =
        if 0 ≤ z then sgn m (Sum.elim (fun a => a.1) (fun a => a.1) i) *
          bXt.repr ((A j d m k).coeff z.toNat) i else 0) ∧
      (∀ (i : IX) j d m k z, coefW (Φθ (.inl i) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bX i.1).repr (((B j d m k).coeff z.toNat) i.1) i.2 else 0) ∧
      (∀ (l : Fin (r - 1)) (i : IZ) j d m k z, coefW (Φθ (.inr ⟨i.1,l,i.2⟩) j) d m k z =
        if 0 ≤ z then sgn m i.1 *
          (bZ i.1).repr ((ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((C l j d m k).coeff z.toNat)) i.1) i.2 else 0) ∧
      IsUnit Aθ ∧
      (∀ i j, IsLoopBulkSubstitution p eW Vθ ((Φθ * Ring.inverse Aθ) i j) (ΨW i j)) ∧
      ∀ i j d m k z, coef (Ψ i j) d m k z = coefW (ΨW i j) (curve d) m k z) ∧
    let exponent := masterFourierNovikovExponents X I r hr codimension g
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    ∃ (base : Module.Basis IX ℂ HX) (center : Module.Basis IZ ℂ HZ),
      (∀ i, base i = φX i) ∧ (∀ i, center i = φZ i) ∧
      let c (i : K) := ((coords i).coeff 0).coeff 0
      let t (i : IX) := gen (.inl i) + emb (c (.inl i))
      let s (j : Fin (r-1)) (i : IZ) :=
        let q := c (.inr ⟨i.1,j,i.2⟩)
        let shift := (((r-1 : ℕ) : ℂ) * lambdaPhase r j.val) * (center.repr 1 i)
        let hj := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension j)
        gen (.inr ⟨i.1,j,i.2⟩) + emb (q + HahnSeries.single (-(stride : ℤ)) shift -
          HahnSeries.single 0 (center.repr hj i))
      let atZero (a : R) : R := TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
      ∃ (MX : Matrix IX IX R) (MZ : Fin (r-1) → Matrix IZ IZ R),
        IsDescendantMatrixEvaluation X base deg p DX e (fun d => (d.val, 0)) (fun _ => 1) t MX ∧
        (∀ j, IsDescendantMatrixEvaluation Z center deg p DX e
          (fun d => ((exponent.2.2 d).1.1, (stride : ℤ) * (exponent.2.2 d).2))
          (fun d => Complex.exp (hScalar r j.val * ((exponent.2.2 d).2 : ℂ))) (s j) (MZ j)) ∧
        -- Removing the constant divisor by the divisor equation contributes
        -- exp(h_j/z) on the left. The remaining normalizer is exp((h_j-a_j)/z).
        let cupX : Matrix IX IX (LaurentSeries ℂ) := Matrix.of fun i j =>
          ∑ a, c (.inl a) * HahnSeries.C (base.repr (base a * base j) i)
        let cupZ (l : Fin (r-1)) : Matrix IZ IZ (LaurentSeries ℂ) := Matrix.of fun i j =>
          ∑ a, ((s l a).coeff 0).coeff 0 * HahnSeries.C (center.repr (center a * center j) i)
        let normalizes (J : Type) [Fintype J] (cup : Matrix J J (LaurentSeries ℂ))
            (A : Matrix J J R) :=
          IsUnit A ∧ ∀ i j k z, coef (Ring.inverse A i j) 0 0 k z =
            if z ≤ 0 then
              (((-cup) ^ (-z).toNat) i j).coeff k / (Nat.factorial (-z).toNat : ℂ)
            else 0
        normalizes IX cupX (MX.map atZero) ∧
        (∀ l, normalizes IZ (cupZ l) ((MZ l).map atZero)) ∧
        let nx := Ring.inverse (MX.map atZero) * MX
        let nz (j : Fin (r-1)) := Ring.inverse ((MZ j).map atZero) * MZ j
        ∀ i j, M i j = match i, j with
          | .inl a, .inl b => nx a b
          | .inr ⟨d, l, a⟩, .inr ⟨d', l', b⟩ => if l = l' then nz l ⟨d,a⟩ ⟨d',b⟩ else 0
          | _, _ => 0

end HodgeAtoms
