module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.coordinate_inverse
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_connection_data
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.reconstruction_input_series.api
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.slice_ramification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_vfields
public noncomputable section

open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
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

/-- In the center-branch rows the divisor connection on the full lattice uses the
zero-extended center coordinates, the branch character and signed columns. -/
theorem sliceDivisor_center_columns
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
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let IZ := Σ q, ιZ q
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℕ := if Even r then 1 else 2
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let L := (N₁[X.over] × (Fin 3 → ℤ)) × ℤ
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let φZ (i : IZ) : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2))
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hd : l.1.1 ∈ DX then
        if l.1.2 = 0 then (((coords i).coeff ⟨l.1.1,hd⟩).coeff m).coeff l.2 else 0 else 0
    let τY (l : L) (m : K →₀ ℕ) : HY :=
      if l = 0 then ∑ a, if m = Finsupp.single a 1 then bXt a else 0 else 0
    let τZ (t : Fin (r - 1)) (l : L) (m : K →₀ ℕ) : HZ :=
      ∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) l m • φZ i +
        (if l = (0, -(stride : ℤ)) ∧ m = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0) -
        (if l = 0 ∧ m = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0)
    let entry (t : Fin (r - 1)) (i : IZ) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1.1 ∈ DX then
        if l.1.2 = 0 then (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          (((((Ψ (.inr ⟨i.1, t, i.2⟩) j).coeff ⟨l.1.1,hd⟩).coeff m).coeff l.2).coeff n) else 0 else 0
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    let unitColumn (j : K) (l : L) (m : K →₀ ℕ) : Polynomial HY :=
      if l = 0 ∧ m = 0 then Polynomial.C (bXt j) else 0
    let exY (d : effectiveNumericalCurveClasses Xt.structureMap) : L :=
      (((ex.2.1 d).1, 0), (stride : ℤ) * ((r : ℤ) - 1) * (ex.2.1 d).2 2)
    let exZ (d : effectiveNumericalCurveClasses cn.1.structureMap) : L :=
      (((ex.2.2 d).1.1, 0), (stride : ℤ) * (ex.2.2 d).2)
    let chZ (t : Fin (r - 1)) (d : effectiveNumericalCurveClasses cn.1.structureMap) : ℂ :=
      Complex.exp (hScalar r t.val * ((ex.2.2 d).2 : ℂ))
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    let chow := (cycleClass (X := X.over.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.over.left ≤ cyclesOfDimension X.over.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl := (projectiveCycleClass X.over 1).toAddMonoidHom.comp (rationalize.comp chow)
    let mk := QuotientAddGroup.mk' (⨅ L, (oneCyclePairing X.over.hom L).ker)
    ∀ (ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2) (χ : N₁[X.over] →+ ℂ),
    (∀ β, χ (mk β) = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    ∀ wt : L →+ ℂ, (∀ l, wt ((l, 0), 0) = χ l) → (∀ k, wt (0, k) = 0) →
      (∀ k, wt ((0, Pi.single 2 k), 0) = 0) →
    let ξX : HX := DirectSum.of _ 2 ξ
    let ξY : HY := ordinaryCohomologyPullback ℂ (Point.continuousMap
      (Over.homMk I.blowUpπ rfl : Xt.over ⟶ X.over)) ξX
    let ξZ : HZ := ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (ordinaryCohomologyPullback ℂ (Point.continuousMap
        (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) ξX)
    ∃ (v : Fin (r - 1) → K → L → (K →₀ ℕ) → Polynomial HZ)
      (nY nZ : ℕ) (cY : Module.Basis (Fin nY) ℂ HY) (cZ : Module.Basis (Fin nZ) ℂ HZ)
      (dY : Fin nY → ℕ) (dZ : Fin nZ → ℕ)
      (BY : HY ≃ₗ[ℂ] Module.Dual ℂ HY) (BZ : HZ ≃ₗ[ℂ] Module.Dual ℂ HZ)
      (corY : effectiveNumericalCurveClasses Xt.structureMap → ℕ → List HY → Module.Dual ℂ HY)
      (corZ : effectiveNumericalCurveClasses cn.1.structureMap → ℕ → List HZ → Module.Dual ℂ HZ),
      (∀ t j l m n, (v t j l m).coeff n = ∑ i : IZ, entry t i j l m n • φZ i) ∧
      (∀ i, ∃ x, cY i = DirectSum.of _ (dY i) x) ∧ (∀ i, ∃ x, cZ i = DirectSum.of _ (dZ i) x) ∧
      OrdinaryFundamentalSolutionInputs Xt BY corY ∧ OrdinaryFundamentalSolutionInputs cn.1 BZ corZ ∧
      ∀ t j l m,
        let src := divisorVPrime Xt deg exY (fun _ => 1) cY dY BY corY wt ξY τY (unitColumn j)
        divisorVPrime cn.1 deg exZ (chZ t) cZ dZ BZ corZ wt ξZ (τZ t) (v t j) l m =
          ∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            ∑ i, bXt.repr ((src s.1 s.2).coeff 0) i • v t i (l - s.1) (m - s.2) := by
  intro K DX e p S₀ R ux uz IZ Xt cn deg stride ex L HX HY HZ φZ actual hbasis coords Ψ M hactual
  intro point τY τZ entry sign unitColumn exY exZ chZ
  intro chow rationalize cl mk
  intro ξ χ hχ wt hwt1 hwt2 hwt3 ξX ξY ξZ
  let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  obtain ⟨curve, hcurve, hfam, ⟨A, B, C, Aθ, Φθ, ΨW, Tθ, Vθ, hc, hT, hV, ha, hx, hz,
    hu, hsub, hproj⟩, base, center, hb, hcenter, _⟩ :=
    (iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h bX bZ
      hUnitX hUnitZ frame P one hOne hP bXt coords Ψ M).mp hactual
  obtain ⟨V, U, hadm, hn, hcoords, _⟩ :=
    (isTranslatedSliceCoordinateFamily_iff p e eW curve stride _ _ _ _).mp hfam
  have hen := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension _ g ampleW
  have hs : 0 < stride := by unfold stride; split <;> decide
  choose UW hUW using fun i => novikovSuper_ramify_curve p eW eW hen.2 id stride hs (U i)
  obtain ⟨vX, vZ, hvX, hvZ⟩ := exists_vXZ X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt base center hb hcenter ΨW
  obtain ⟨hsΨ, hsU⟩ := iritaniActualComparison_curve_support X I r hr codimension g ampleX ampleW h
    bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis A B C Aθ Φθ ΨW Tθ Vθ hc hT hV ha hx hz
    hu hsub V U UW hadm hn hUW
  have hrestrict (F : Wdeg → ℂ) (G : DX → ℂ)
      (hsupp : ∀ d, F d ≠ 0 → ∃ d' : DX, d.val = (d'.val, 0))
      (hp : ∀ d, G d = F (curve d)) (l : L) :
      (if hl : l.1 ∈ Wdeg then F ⟨l.1,hl⟩ else 0) =
      if hd : l.1.1 ∈ DX then (if l.1.2 = 0 then G ⟨l.1.1,hd⟩ else 0) else 0 := by
    by_cases he : ∃ d : DX, l.1 = (d.val, 0)
    · obtain ⟨d, hd⟩ := he
      have hl : l.1 ∈ Wdeg := (hd.trans (hcurve d).symm) ▸ (curve d).property
      have h₁ : l.1.1 = d.val := congrArg Prod.fst hd
      have hm : l.1.1 ∈ DX := h₁.symm ▸ d.property
      rw [dite_eq_left hl, dite_eq_left hm, ite_eq_left (congrArg Prod.snd hd), hp]
      exact congrArg F (Subtype.ext (hd.trans (by
        rw [hcurve]; exact Prod.ext h₁.symm rfl)))
    have hzero : (if hl : l.1 ∈ Wdeg then F ⟨l.1,hl⟩ else 0) = 0 := by
      split
      · exact Classical.byContradiction fun hne => he (hsupp _ hne)
      · rfl
    rw [hzero]
    split
    · rename_i hd
      exact (ite_eq_right (fun hz => he ⟨⟨l.1.1,hd⟩, Prod.ext rfl hz⟩)).symm
    · rfl
  have hpt (i : K) (l : L) (m : K →₀ ℕ) :
      (if hl : l.1 ∈ Wdeg then (((UW i).coeff ⟨l.1,hl⟩).coeff m).coeff l.2 else 0) =
        point i l m :=
    hrestrict (fun d => (((UW i).coeff d).coeff m).coeff l.2)
      (fun d => (((coords i).coeff d).coeff m).coeff l.2)
      (fun d => hsU i d m l.2) (fun d => (hcoords i d m l.2).trans (hUW i (curve d) m l.2).symm) l
  obtain ⟨nY, cY, dY, hcY⟩ := bulkExistsHomogeneousBasis Xt
  obtain ⟨nX, cX, dX, hcX⟩ := bulkExistsHomogeneousBasis X
  obtain ⟨nZ, cZ, dZ, hcZ⟩ := bulkExistsHomogeneousBasis cn.1
  obtain ⟨BY, corY, hY⟩ := ordinaryFSInputsExist Xt
  obtain ⟨BX, corX, hX⟩ := ordinaryFSInputsExist X
  obtain ⟨BZ, corZ, hZ⟩ := ordinaryFSInputsExist cn.1
  refine ⟨vZ, nY, nZ, cY, cZ, dY, dZ, BY, BZ, corY, corZ, ?_, hcY, hcZ, hY, hZ, ?_⟩
  · intro t j l m n
    rw [hvZ t j l m n]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact hrestrict
      (fun d => (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
        (((((ΨW (.inr ⟨i.1, t, i.2⟩) j).coeff d).coeff m).coeff l.2).coeff n))
      (fun d => (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
        (((((Ψ (.inr ⟨i.1, t, i.2⟩) j).coeff d).coeff m).coeff l.2).coeff n))
      (fun d hne => hsΨ (.inr ⟨i.1, t, i.2⟩) j d m l.2 n (right_ne_zero_of_mul hne))
      (fun d => congrArg (_ * ·) (hproj (.inr ⟨i.1, t, i.2⟩) j d m l.2 n)) l
  · intro t j l m
    have key := ((iritaniActualComparison_connection X I r hr codimension g ampleX ampleW h
      bX bZ hUnitX hUnitZ frame P one hOne hP bXt hbasis A B C Aθ Φθ ΨW Tθ Vθ hc hT hV ha hx hz
      hu hsub V U UW hadm hn hUW vX vZ hvX hvZ
      cY cX cZ dY dX dZ hcY hcX hcZ BY BX BZ corY corX corZ hY hX hZ).2
      ξ χ hχ wt hwt1 hwt2 hwt3 j l m).2 t
    have ht : τZ t = fun (q : L) (u : K →₀ ℕ) =>
        ∑ i : IZ, (if hl : q.1 ∈ Wdeg then
          (((UW (.inr ⟨i.1,t,i.2⟩)).coeff ⟨q.1,hl⟩).coeff u).coeff q.2 else 0) • φZ i +
        (if q = (0, -(stride : ℤ)) ∧ u = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0) -
        (if q = 0 ∧ u = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (masterCenterBranchShift X I r hr codimension t) else 0) := by
      funext q u
      have hsum : (∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) q u • φZ i) =
          ∑ i : IZ, (if hl : q.1 ∈ Wdeg then
            (((UW (.inr ⟨i.1,t,i.2⟩)).coeff ⟨q.1,hl⟩).coeff u).coeff q.2 else 0) • φZ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact congrArg (fun z : ℂ => z • φZ i) (hpt (.inr ⟨i.1, t, i.2⟩) q u).symm
      change ((∑ i : IZ, point (.inr ⟨i.1, t, i.2⟩) q u • φZ i) +
          (if q = (0, -(stride : ℤ)) ∧ u = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0)) -
          (if q = 0 ∧ u = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension t) else 0) =
        ((∑ i : IZ, (if hl : q.1 ∈ Wdeg then
            (((UW (.inr ⟨i.1,t,i.2⟩)).coeff ⟨q.1,hl⟩).coeff u).coeff q.2 else 0) • φZ i) +
          (if q = (0, -(stride : ℤ)) ∧ u = 0 then (((r - 1 : ℕ) : ℂ) * lambdaPhase r t.val) • 1 else 0)) -
          (if q = 0 ∧ u = 0 then ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (masterCenterBranchShift X I r hr codimension t) else 0)
      rw [hsum]
    rw [ht]
    exact key
end HodgeAtoms
