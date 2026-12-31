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
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.degrees
import HodgeAtoms.Nodes.«def».iritani.finite_slice_normalized_series.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.point_order
import HodgeAtoms.Nodes.def.iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.def.iritani.novikov_super_inverse.triangular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.coordinate_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.slice_divisor_translated_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.source_comparison.cohomology_bases
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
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

/-- On the base rows the translated divisor star acts by the cup and energy matrices. -/
@[blueprint "HodgeAtoms.sliceDivisor_base_star"]
theorem sliceDivisor_base_star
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
    let scalar (a : LaurentSeries ℂ) : S₀ := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ a)
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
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
    ∀ ξ : Hℂ (TopCat.of (ComplexPoint X.over)) 2,
    (∀ β, ((ampleCurveEnergy X.structureMap ampleX (mk β) : ℝ) : ℂ) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X.over)) 2 ξ (cl β)) →
    let loopConst (C : Matrix K K R) := ∀ (i j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      z ≠ 0 → coef (C i j) d m k z = 0
    let constMatrix (H : Matrix K K ℂ) : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (H i j))))
    let cupBase : Matrix K K ℂ := fun
      | .inl a, .inl b => (bX a.1).repr
          (((DirectSum.of _ 2 ξ * DirectSum.of _ b.1 (bX b.1 b.2) :
            OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)) a.1) a.2
      | .inr a, .inr b => if a.2.1 = b.2.1 then (bZ a.1).repr
          (((ordinaryCohomologyPullback ℂ (Point.continuousMap
              (Over.homMk I.subschemeι rfl : Z[X.over,I] ⟶ X.over)) (DirectSum.of _ 2 ξ) *
            DirectSum.of _ b.1 (bZ b.1 b.2.2) :
            OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ)) a.1) a.2.2 else 0
      | _, _ => 0
    let actual := IritaniReconstructionInputSeries X I r hr codimension g ampleX ampleW h bX bZ hUnitX hUnitZ frame P one hOne hP bXt
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (coords : K → S₀) (Ψ M : Matrix K K R), actual coords Ψ M →
    let f (i : K) : S₀ := coords i - scalar (((coords i).coeff 0).coeff 0)
    ∀ T₁ : Matrix K K R, loopConst T₁ →
      (∀ i j d m k, coef (T₁ i j) d m k 0 = coef (M i j) d m k (-1)) →
    ∀ T : Matrix K K R, (∀ i j, IsLoopBulkSubstitution p e f (T₁ i j) (T i j)) →
    let energyD (U V : Matrix K K R) := ∀ i j d m k z,
      coef (V i j) d m k z = (e d : ℂ) * coef (U i j) d m k z
    ∀ T' : Matrix K K R, energyD T T' →
    let IX := Σ q, ιX q
    let L := N₁[X.over] × ℤ
    ∀ wt : L →+ ℂ, (∀ l, wt l = (ampleCurveEnergy X.structureMap ampleX l.1 : ℂ)) →
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HY := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let φX (i : IX) : HX := DirectSum.of _ i.1 (bX i.1 i.2)
    let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1)
    let point (i : K) (l : L) (m : K →₀ ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (((coords i).coeff ⟨l.1,hd⟩).coeff m).coeff l.2 else 0
    let τX (l : L) (m : K →₀ ℕ) : HX := ∑ i, point (.inl i) l m • φX i
    (∀ (i : Σ q, ιX q) (j : K) (d : DX) (m : K →₀ ℕ) (k z : ℤ),
      coef (Ψ (.inl i) j) d m k z ≠ 0 →
        (TauCeti.oddDegree p m : ZMod 2) = i.1 + (δ j : ZMod 2)) →
    let entry (i : IX) (j : K) (l : L) (m : K →₀ ℕ) (n : ℕ) : ℂ :=
      if hd : l.1 ∈ DX then
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          (((((Ψ (.inl i) j).coeff ⟨l.1,hd⟩).coeff m).coeff l.2).coeff n) else 0
    let exX (d : effectiveNumericalCurveClasses X.structureMap) : L := (d.val, 0)
    ∀ (base : Module.Basis IX ℂ HX), (∀ i, base i = φX i) →
    ∀ (v : K → L → (K →₀ ℕ) → Polynomial HX),
      (∀ j l m n, (v j l m).coeff n = ∑ i : IX, entry i j l m n • φX i) →
    ∀ (nX : ℕ) (cX : Module.Basis (Fin nX) ℂ HX) (dX : Fin nX → ℕ)
      (BX : HX ≃ₗ[ℂ] Module.Dual ℂ HX)
      (corX : effectiveNumericalCurveClasses X.structureMap → ℕ → List HX → Module.Dual ℂ HX),
      (∀ i, ∃ x, cX i = DirectSum.of _ (dX i) x) →
      OrdinaryFundamentalSolutionInputs X BX corX →
    ∀ (i : IX) (j : K) (d : DX) (m : K →₀ ℕ) (k : ℤ) (w : ℕ), TauCeti.OddSquarefree p m →
      base.repr ((bulkStarFamily X deg exX (fun _ => 1) cX dX BX corX τX 0
        (divisorLetterFamily wt (DirectSum.of _ 2 ξ) τX) (v j) (d.val,k) m).coeff w) i =
        (-1 : ℂ) ^ (TauCeti.oddDegree p m * i.1) *
          coef (((constMatrix cupBase + T') * Ψ) (.inl i) j) d m k w := by
  intro K DX e p S₀ R ux uz scalar coef Xt deg chow rationalize cl mk ξ hξ loopConst
    constMatrix cupBase actual hbasis coords Ψ M hActual f T₁ hT₁ hx T hs energyD T' hd
    IX L wt hwt HX HY φX δ point τX hΨ entry exX base hb
    v hv nX cX dX BX corX hcX hIn i j d m k w hm
  have hfpar := reconstructionCoordinate_parity X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis coords Ψ M hActual
  let stride : ℤ := if Even r then 1 else 2
  dsimp only [actual] at hActual
  rw [HodgeAtoms.iritaniReconstructionInputSeries_def X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt] at hActual
  obtain ⟨curve, hcurve, hSlice, hCompar, hBase⟩ := hActual
  obtain ⟨base₀, center, hbase₀, hcenter, MX, MZ, hMX, hMZ, hNormX, hNormZ, hMformula⟩ := hBase
  have he : base₀ = base := Module.Basis.eq_of_apply_eq fun r => (hbase₀ r).trans (hb r).symm
  subst base₀
  have hpoint := translatedSlice_point_order X I r hr codimension g ampleX ampleW h bX bZ
    hUnitX hUnitZ frame P one hOne hP bXt hbasis curve coords hcurve hSlice
  let c (i : K) := ((coords i).coeff 0).coeff 0
  let maps := finiteSliceNormalizedSeries X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt ampleW
  let Wdeg := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
  let eW := masterEffectiveEnergy X.over I r hr codimension g
    (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ampleW
  let grading := (equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2
  let sliceDeg : K → ℤ := Sum.elim (fun i : Σ q, ιX q => (i.1 : ℤ))
    (fun i : Σ q, Fin (r - 1) × ιZ q => (i.1 : ℤ) + 2 * (i.2.1.val : ℤ) + 2)
  have hhom := finiteSliceNormalizedSeries_homogeneous X I r hr codimension g h bX bZ ux uz N
    frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨-, V₀, -, huniq, -, -, -, hsub⟩ :=
    finiteSliceNormalizedSeries_blowup_inverse X I r hr codimension g h bX bZ ux uz N
      frame.basis one frame.degree hOne frame.homogeneous P hP bXt hbasis ampleW
  obtain ⟨V, U, hV, hSub, hcoords, hf⟩ :=
    (isTranslatedSliceCoordinateFamily_iff _ _ _ _ _ _ _ _ _).mp hSlice
  have hcoords_stride : ∀ (α : K) (d : DX) (m : K →₀ ℕ) (k : ℤ),
      (((coords α).coeff d).coeff m).coeff k =
        if stride ∣ k then (((U α).coeff (curve d)).coeff m).coeff (k / stride) else 0 := by
    intro α d m k
    rw [hcoords α d m k]
    have hs : (((if Even r then 1 else 2 : ℕ) : ℤ)) = stride := by
      dsimp only [stride]
      split_ifs <;> simp
    rw [hs]
  have hinv : ∀ (V' : K → 𝒮(p,eW,LaurentSeries ℂ)),
      IsAdmissibleCoordinateInverse p eW maps.1 V' →
      ∀ (δ : ℤ) (a b : 𝒮(p,eW,LaurentSeries ℂ)),
        (∀ (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ δ →
            ((a.coeff d).coeff n).coeff k = 0) →
        NovikovSuperSubstitution p eW V' a b →
        ∀ (d : Wdeg) (n : K →₀ ℕ) (k : ℤ),
          grading d.val - 2 * k + n.sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ δ →
            ((b.coeff d).coeff n).coeff k = 0 := by
    intro V' hV' δ a b ha hsubst
    have hVV : V' = V₀ := huniq V' fun α =>
      ((isAdmissibleCoordinateInverse_iff _ _ _ _).mp hV' α).2.2
    subst hVV
    exact hsub δ a b ha hsubst
  have hcBaseOdd : ∀ (i : IX), (i.1 : ZMod 2) ≠ 0 → c (.inl i) = 0 := by
    intro i hodd
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_zero]
    show (((coords (.inl i)).coeff 0).coeff 0).coeff k = 0
    rw [hcoords_stride (.inl i) 0 0 k]
    split_ifs with hdiv
    · have hne : grading (curve 0).val - 2 * (k / stride) +
          (0 : K →₀ ℕ).sum (fun α e => (e : ℤ) * (2 - sliceDeg α)) ≠ 2 - (i.1 : ℤ) := by
        rw [show (curve 0).val = (0 : _ × (Fin 3 → ℤ)) from hcurve 0]
        have hg0 : grading (0 : _ × (Fin 3 → ℤ)) = 0 := map_zero grading
        rw [hg0, Finsupp.sum_zero_index]
        simp only [add_zero, zero_sub]
        intro heq
        have hi : (i.1 : ℤ) = 2 * (k / stride) + 2 := by omega
        apply hodd
        have hcast : ((i.1 : ℤ) : ZMod 2) = (i.1 : ZMod 2) := by norm_num
        rw [hi] at hcast
        have hz : (((2 * (k / stride) + 2 : ℤ)) : ZMod 2) = 0 := by
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          rw [h2, zero_mul, zero_add]
        exact hcast.symm.trans hz
      exact hinv V hV (2 - (i.1 : ℤ)) (maps.2.1 i) (U (.inl i))
        (fun d n k h => hhom.2.1 i d n k h) (hSub (.inl i)) (curve 0) 0
        (k / stride) hne
    · rfl
  have hp_deg : ∀ k : K, (deg k : ZMod 2) = p k := by
    intro k
    cases k with
    | inl i => simp [deg, p]
    | inr i => simp [deg, p]
  have hpos : ∀ x : DX, x ≠ 0 → 0 < e x := fun x hx =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).1 x hx
  have hfin : ∀ B : ℝ, {x : DX | e x < B}.Finite := fun B =>
    (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX).2 B
  have : Nonempty IX := ⟨i⟩
  letI : DecidableEq IX := fun i j => Classical.propDecidable (i = j)
  have : IsProper (X.over.left ↘ Spec (.of Complex)) :=
    AlgebraicGeometry.IsProjective.isProper (f := X.structureMap) (h := X.projective)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap :=
    SmoothOfRelativeDimension.of_isIntegral (f := X.structureMap)
  have : Smooth (X.over.left ↘ Spec (.of Complex)) := X.smooth
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.over.left ↘ Spec (.of Complex)) :=
    SmoothOfRelativeDimension.of_isIntegral (f := X.over.left ↘ Spec (.of Complex))
  have hf0 (r : K) : ((f r).coeff 0).coeff 0 = 0 := by
    unfold f scalar
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C, sub_self]
  have hu (r : IX) : f (.inl r) + scalar (c (.inl r)) = coords (.inl r) :=
    sub_add_cancel _ _
  have hpar (r : IX) (q : DX) (n : K →₀ ℕ) (t : ℤ)
      (hn : (((coords (.inl r)).coeff q).coeff n).coeff t ≠ 0) :
      (r.1 : ZMod 2) = TauCeti.oddDegree p n := by
    by_contra hneq
    have hz : ((f (.inl r)).coeff q).coeff n = 0 :=
      Classical.byContradiction fun h => hneq (hfpar (.inl r) q n h).symm
    apply hn
    rw [← hu r, TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      hz,zero_add]
    by_cases hq : q = 0
    · subst q
      by_cases hn : n = 0
      · subst n
        have ho : (r.1 : ZMod 2) ≠ 0 := by simpa using hneq
        simp [scalar,hcBaseOdd r ho]
      simp [scalar,TauCeti.NovikovSeries.coeff_single_same,TauCeti.SuperMvPowerSeries.coeff_C_of_ne_zero hn]
    simp [scalar,TauCeti.NovikovSeries.coeff_single_of_ne hq]
  have hτ : τX = fun (l : L) (n : K →₀ ℕ) =>
      if h : l.1 ∈ DX then ∑ r : IX, ((((coords (.inl r)).coeff ⟨l.1,h⟩).coeff n).coeff l.2) •
        base r else 0 := by
    funext l n
    by_cases h : l.1 ∈ DX
    · simp only [τX,point,dite_eq_left h,hb]
      rfl
    · simp [τX,point,h]
  have hres := sliceDivisor_translated_block X base δ (fun r => r.1)
    (fun r => ⟨bX r.1 r.2, hb r⟩) deg p (fun r => by rw [← ZMod.intCast_eq_one_iff_odd,hp_deg])
    DX (ampleCurveEnergy X.structureMap ampleX) e rfl hpos hfin exX (fun q => q.property)
    (fun _ => 1) Sum.inl Sum.inl_injective (fun _ => rfl) (fun _ => rfl)
    (fun r => c (.inl r)) f hf0 hfpar MX hMX rfl rfl hNormX.1
  dsimp only at hres
  have hu' (r : IX) : f (.inl r) + TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))
      (c (.inl r))) = coords (.inl r) := hu r
  simp only [hu'] at hres
  rw [hτ]
  refine hres ?_ ?_ hpoint.1 hpar ?_ (fun q h => Subtype.ext h) ?_ (by simp)
    wt ξ hwt ?_ cupBase ?_ ?_ T₁ T T' Ψ hT₁ ?_ ?_ hs hd hΨ cX dX hcX BX corX hIn
    j (v j) ?_ i d m k w hm
  · intro i j k z hz
    have h := hNormX.2 i j k z.toNat
    rw [Int.toNat_of_nonneg (le_of_lt hz),ite_eq_right (not_le.mpr hz)] at h
    exact h
  · intro i j k
    have h := hNormX.2 i j k 0
    dsimp only [coef] at h ⊢
    rw [h]
    by_cases hij : i = j <;> simp [hij,HahnSeries.coeff_one]
  · intro x
    exact Set.Subsingleton.finite fun a ha b hb => Subtype.ext (Eq.trans ha (Eq.symm hb))
  · intro x y
    exact Prod.ext rfl (zero_add _).symm
  · intro q
    rw [hwt]
    change ((ampleCurveEnergy X.structureMap ampleX q.val : ℝ) : ℂ) = _
    generalize q.val = y
    refine QuotientAddGroup.induction_on y ?_
    intro z
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : IsLocallyNoetherian X.over.left := inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : IsProjective X.over.hom := X.projective
    letI : LocallyOfFiniteType (X.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : SecondCountableTopology (ComplexPoint X.over) := ComplexPoint.secondCountableTopology X.over
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
    exact (hξ z).trans (((numericalPairing X.over (TopologicalSpace.dim X.over.left)).2.choose_spec.1 ξ z).symm)
  · intro i j
    obtain ⟨B₀,hB₀,hrepr⟩ := exists_directSum_basis
      (M := fun q : ℕ => Hℂ (TopCat.of (ComplexPoint X.over)) q) bX
    have hB : base = B₀ := Module.Basis.eq_of_apply_eq fun a => (hb a).trans (hB₀ a).symm
    rw [hb j,hB,hrepr]
  · intro i r hr
    cases r with
    | inl s => exact False.elim (hr ⟨s,rfl⟩)
    | inr s => rfl
  · intro i j d m k
    apply (hx (.inl i) (.inl j) d m k).trans
    rw [hMformula]
    dsimp only [coef]
    congr! 12
  · intro i r hr d m k
    apply (hx (.inl i) r d m k).trans
    rw [hMformula]
    cases r with
    | inl b => exact False.elim (hr ⟨b,rfl⟩)
    | inr b => obtain ⟨q,t,b⟩ := b; simp [coef]
  · intro l m n
    simp only [hv,entry,hb]
end HodgeAtoms
